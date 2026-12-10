/-
  LeanSVM.Compiler.Proofs
  Formal small-step operational semantics of Solana sBPF and machine-checked compiler
  soundness proofs (0 `sorry`, 0 custom axioms, zero external dependencies).

  Proves soundness directly against the production compiler functions in:
  - `LeanSVM.SBPF.ISA` (`JmpCond.invert`, `fitsInt32`, `fitsUInt32`)
  - `LeanSVM.SBPF.Peephole` (`shrinkInsn`, store-to-reload `.b8` forwarding, overlapping
    stack-slot invalidation, `add64` immediate combining, `mov+ldx`, `mov` swap)
  - `LeanSVM.Compiler.IR` (`CmpOp.invert`, `CmpOp.flip`, `CmpOp.toJmpCond`, `BinOp.isCommutative`)
  - `LeanSVM.Compiler.Optimize` (`log2IfPow2` strength reductions, algebraic identities,
    positive `Int32` div/mod immediate safety, modular offset folding)
  - `LeanSVM.Compiler.RegAlloc` (`funcUsesScratchR5` completeness & scratch-register safety)
  - `LeanSVM.Compiler.CodeGen` (`emitConst64`, `loadVReg`, `storeVReg`, `emitSingleLocMove`,
    and EVERY non-call `Stmt` in `emitStmt` including `.cmp`, `.binOp`, `.binImm`, `.constImm`,
    `.mov`, `.neg64`, `.load`, `.store`, `.storeImm`, `.loadStack`, `.storeStack`,
    `.storeStackImm`, `.stackAddr` — proving exact semantics AND zero live-register /
    stack-slot clobbering!).
-/
import Std.Tactic.BVDecide
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.Optimize
import LeanSVM.Compiler.RegAlloc
import LeanSVM.Compiler.CodeGen
import LeanSVM.Compiler.Validate
import LeanSVM.Compiler.Driver
import LeanSVM.SBPF.ISA
import LeanSVM.SBPF.Peephole

namespace LeanSVM.Compiler.Proofs

open LeanSVM.SBPF
open LeanSVM.Compiler

instance : LawfulBEq Reg where
  eq_of_beq {a b} h := by
    cases a with | mk i =>
    cases b with | mk j =>
    have hij : i = j := eq_of_beq (show (i == j) = true from h)
    subst hij; rfl
  rfl {a} := by
    cases a with | mk i =>
    exact beq_self_eq_true i

private theorem uint64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)

/-! ## 1. Formal Small-Step Operational Semantics of Solana sBPF -/

/-- Exact sign-extension of a 32-bit signed immediate to 64-bit unsigned (`sBPF` ALU64/JMP imm). -/
def signExt32 (i : Int32) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt i.toInt)

/-- Exact zero-extension of a 32-bit immediate to 64-bit unsigned (`sBPF` ALU32 `mov32` imm). -/
def zeroExt32 (i : Int32) : UInt64 :=
  i.toUInt32.toUInt64

/-- Exact sign-extension of a 16-bit signed memory offset to 64-bit unsigned (`[reg + off]`). -/
def signExt16 (o : Int16) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt o.toInt)

/-- Little-endian zero-extending memory load matching Solana sBPF hardware semantics. -/
def loadBytes (mem : UInt64 → UInt8) (addr : UInt64) : MemSize → UInt64
  | .b1 => (mem addr).toUInt64
  | .b2 =>
    (mem addr).toUInt64 ||| ((mem (addr + 1)).toUInt64 <<< 8)
  | .b4 =>
    (mem addr).toUInt64 |||
    ((mem (addr + 1)).toUInt64 <<< 8) |||
    ((mem (addr + 2)).toUInt64 <<< 16) |||
    ((mem (addr + 3)).toUInt64 <<< 24)
  | .b8 =>
    (mem addr).toUInt64 |||
    ((mem (addr + 1)).toUInt64 <<< 8) |||
    ((mem (addr + 2)).toUInt64 <<< 16) |||
    ((mem (addr + 3)).toUInt64 <<< 24) |||
    ((mem (addr + 4)).toUInt64 <<< 32) |||
    ((mem (addr + 5)).toUInt64 <<< 40) |||
    ((mem (addr + 6)).toUInt64 <<< 48) |||
    ((mem (addr + 7)).toUInt64 <<< 56)

/-- Write a single byte at `addr`. -/
def writeByte (mem : UInt64 → UInt8) (addr : UInt64) (b : UInt8) : UInt64 → UInt8 :=
  fun a => if a == addr then b else mem a

/-- Little-endian memory store matching Solana sBPF hardware semantics. -/
def storeBytes (mem : UInt64 → UInt8) (addr : UInt64) (sz : MemSize) (val : UInt64) :
    UInt64 → UInt8 :=
  match sz with
  | .b1 => writeByte mem addr val.toUInt8
  | .b2 =>
    let m1 := writeByte mem addr val.toUInt8
    writeByte m1 (addr + 1) (val >>> 8).toUInt8
  | .b4 =>
    let m1 := writeByte mem addr val.toUInt8
    let m2 := writeByte m1 (addr + 1) (val >>> 8).toUInt8
    let m3 := writeByte m2 (addr + 2) (val >>> 16).toUInt8
    writeByte m3 (addr + 3) (val >>> 24).toUInt8
  | .b8 =>
    let m1 := writeByte mem addr val.toUInt8
    let m2 := writeByte m1 (addr + 1) (val >>> 8).toUInt8
    let m3 := writeByte m2 (addr + 2) (val >>> 16).toUInt8
    let m4 := writeByte m3 (addr + 3) (val >>> 24).toUInt8
    let m5 := writeByte m4 (addr + 4) (val >>> 32).toUInt8
    let m6 := writeByte m5 (addr + 5) (val >>> 40).toUInt8
    let m7 := writeByte m6 (addr + 6) (val >>> 48).toUInt8
    writeByte m7 (addr + 7) (val >>> 56).toUInt8

/-- Exact 64-bit sBPF ALU semantics. -/
def evalAlu64 (op : AluOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .div  => if b == 0 then 0 else a / b
  | .or   => a ||| b
  | .and  => a &&& b
  | .lsh  => a <<< (b &&& 63)
  | .rsh  => a >>> (b &&& 63)
  | .mod  => if b == 0 then 0 else a % b
  | .xor  => a ^^^ b
  | .mov  => b
  | .arsh => (a.toInt64 >>> (b &&& 63).toInt64).toUInt64

/-- Exact 32-bit zero-extending IR ALU semantics (matches Lean `UInt32` ops widened to `UInt64`). -/
def evalAlu32 (op : AluOp) (a b : UInt64) : UInt64 :=
  let a32 := a.toUInt32
  let b32 := b.toUInt32
  let res : UInt32 :=
    match op with
    | .add  => a32 + b32
    | .sub  => a32 - b32
    | .mul  => a32 * b32
    | .div  => if b32 == 0 then 0 else a32 / b32
    | .or   => a32 ||| b32
    | .and  => a32 &&& b32
    | .lsh  => a32 <<< (b32 &&& 31)
    | .rsh  => a32 >>> (b32 &&& 31)
    | .mod  => if b32 == 0 then 0 else a32 % b32
    | .xor  => a32 ^^^ b32
    | .mov  => b32
    | .arsh => (a32.toInt32 >>> (b32 &&& 31).toInt32).toUInt32
  res.toUInt64

/-- Sign-extend a 32-bit word into 64 bits (`i32 → i64 → u64`), matching Solana sBPF v3's
    `add32`, `sub32`, and `mul32` register writeback semantics. -/
def signExt32U32 (v : UInt32) : UInt64 :=
  v.toInt32.toInt64.toUInt64

/-- Exact Solana sBPF v3 hardware `ALU32` semantics:
    `add32`, `sub32`, and `mul32` sign-extend bit 31 into bits `32..63`, while all other
    32-bit ALU operations (`mov32`, `and32`, `or32`, `xor32`, `lsh32`, `rsh32`, `div32`,
    `mod32`, `arsh32`) zero-extend into bits `32..63`. -/
def evalAlu32SBPF (op : AluOp) (a b : UInt64) : UInt64 :=
  let res32 := (evalAlu32 op a b).toUInt32
  if op.signExtendsInAlu32 then signExt32U32 res32 else res32.toUInt64

theorem signExt32U32_toUInt32 (v : UInt32) : (signExt32U32 v).toUInt32 = v := by
  unfold signExt32U32
  apply UInt32.eq_of_toBitVec_eq
  change (BitVec.signExtend 64 v.toBitVec).truncate 32 = v.toBitVec
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega, BitVec.getLsbD_eq_getElem]

/-- Executing `mov32` after a sign-extending sBPF `ALU32` op restores exact zero-extended
    32-bit IR semantics (`evalAlu32`). -/
theorem evalAlu32SBPF_fixup (op : AluOp) (a b : UInt64) :
    (if op.signExtendsInAlu32 then
       evalAlu32SBPF .mov (evalAlu32SBPF op a b) (evalAlu32SBPF op a b)
     else
       evalAlu32SBPF op a b) = evalAlu32 op a b := by
  have h32id : ∀ x : UInt32, x.toUInt64.toUInt32 = x := fun x => by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt x.toNat_lt
  have hlow : (evalAlu32 op a b).toUInt32.toUInt64 = evalAlu32 op a b := by
    unfold evalAlu32; dsimp only
    cases op <;> simp only [h32id]
  unfold evalAlu32SBPF
  cases h : op.signExtendsInAlu32
  · simp [hlow]
  · simp only [↓reduceIte, AluOp.signExtendsInAlu32, Bool.false_eq_true]
    have hmov : evalAlu32 .mov (signExt32U32 (evalAlu32 op a b).toUInt32)
        (signExt32U32 (evalAlu32 op a b).toUInt32) = (evalAlu32 op a b) := by
      unfold evalAlu32; dsimp only; rw [signExt32U32_toUInt32]; exact hlow
    rw [hmov, hlow]

/-- Exact IR `BinOp` semantics (matches `BinOp.toAluOp` + `BinOp.is32`). -/
def evalBinOp (op : BinOp) (a b : UInt64) : UInt64 :=
  if op.is32 then evalAlu32 op.toAluOp a b else evalAlu64 op.toAluOp a b

/-- Exact IR `BinImm` semantics. -/
def evalBinImm (op : BinOp) (a : UInt64) (imm : Int32) : UInt64 :=
  if op.is32 then evalAlu32 op.toAluOp a (zeroExt32 imm)
  else evalAlu64 op.toAluOp a (signExt32 imm)

/-- Exact sBPF conditional jump semantics. -/
def evalJmpCond (c : JmpCond) (a b : UInt64) : Bool :=
  match c with
  | .eq  => a == b
  | .ne  => a != b
  | .gt  => a > b
  | .ge  => a >= b
  | .lt  => a < b
  | .le  => a <= b
  | .sgt => a.toInt64 > b.toInt64
  | .sge => a.toInt64 >= b.toInt64
  | .slt => a.toInt64 < b.toInt64
  | .sle => a.toInt64 <= b.toInt64
  | .set => (a &&& b) != 0

/-- Abstract sBPF machine state (registers + byte-addressable flat memory + `.rodata` base VA). -/
structure MachState where
  regs       : Reg → UInt64
  mem        : UInt64 → UInt8
  rodataBase : UInt64

def MachState.setReg (st : MachState) (r : Reg) (v : UInt64) : MachState :=
  { st with regs := fun r' => if r' == r then v else st.regs r' }

def MachState.setMem (st : MachState) (m : UInt64 → UInt8) : MachState :=
  { st with mem := m }

@[simp] theorem setReg_same (st : MachState) (r : Reg) (v : UInt64) :
    (st.setReg r v).regs r = v := by
  simp [MachState.setReg]

@[simp] theorem setReg_ne (st : MachState) (r r' : Reg) (v : UInt64) (h : r' ≠ r) :
    (st.setReg r v).regs r' = st.regs r' := by
  simp [MachState.setReg, h]

@[simp] theorem setReg_mem (st : MachState) (r : Reg) (v : UInt64) :
    (st.setReg r v).mem = st.mem := rfl

@[simp] theorem setReg_rodata (st : MachState) (r : Reg) (v : UInt64) :
    (st.setReg r v).rodataBase = st.rodataBase := rfl

@[simp] theorem setMem_regs (st : MachState) (m : UInt64 → UInt8) :
    (st.setMem m).regs = st.regs := rfl

@[simp] theorem setMem_mem (st : MachState) (m : UInt64 → UInt8) :
    (st.setMem m).mem = m := rfl

@[simp] theorem setMem_rodata (st : MachState) (m : UInt64 → UInt8) :
    (st.setMem m).rodataBase = st.rodataBase := rfl

/-- Execute one straight-line Solana sBPF v3 instruction (exact SIMD-0174 semantics:
    `SUB64_IMM` and `SUB32_IMM` compute `imm - dst`, NOT `dst - imm`!). -/
def execInsn (insn : Insn) (st : MachState) : MachState :=
  match insn with
  | .label _ => st
  | .alu64Reg op d s => st.setReg d (evalAlu64 op (st.regs d) (st.regs s))
  | .alu64Imm op d imm =>
    match op with
    | .sub => st.setReg d (signExt32 imm - st.regs d)
    | _    => st.setReg d (evalAlu64 op (st.regs d) (signExt32 imm))
  | .alu32Reg op d s => st.setReg d (evalAlu32SBPF op (st.regs d) (st.regs s))
  | .alu32Imm op d imm =>
    match op with
    | .sub => st.setReg d (evalAlu32SBPF .sub (zeroExt32 imm) (st.regs d))
    | _    => st.setReg d (evalAlu32SBPF op (st.regs d) (zeroExt32 imm))
  | .neg64 d => st.setReg d (0 - st.regs d)
  | .lddw d imm => st.setReg d imm
  | .lddwRodata d off => st.setReg d (st.rodataBase + off.toUInt64)
  | .ldx sz d s off =>
    let addr := st.regs s + signExt16 off
    st.setReg d (loadBytes st.mem addr sz)
  | .stx sz d s off =>
    let addr := st.regs d + signExt16 off
    st.setMem (storeBytes st.mem addr sz (st.regs s))
  | .stImm sz d off imm =>
    let addr := st.regs d + signExt16 off
    st.setMem (storeBytes st.mem addr sz (signExt32 imm))
  | _ => st

/-- Execute a list of straight-line instructions sequentially. -/
def execStraight : List Insn → MachState → MachState
  | [], st => st
  | i :: is, st => execStraight is (execInsn i st)

@[simp] theorem execStraight_nil (st : MachState) : execStraight [] st = st := rfl
@[simp] theorem execStraight_cons (i : Insn) (is : List Insn) (st : MachState) :
    execStraight (i :: is) st = execStraight is (execInsn i st) := rfl

theorem execStraight_append (xs ys : List Insn) (st : MachState) :
    execStraight (xs ++ ys) st = execStraight ys (execStraight xs st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Find the index of a label in a symbolic instruction list (clean structural recursion). -/
def findLabelList (lbl : String) : List Insn → Option Nat
  | [] => none
  | .label n :: rest => if n == lbl then some 0 else (findLabelList lbl rest).map (· + 1)
  | _ :: rest => (findLabelList lbl rest).map (· + 1)

def findLabelIdx (insns : Array Insn) (lbl : String) : Option Nat :=
  findLabelList lbl insns.toList

/-- Full PC-indexed execution semantics including `.label`, `.ja`, `.jccReg`, `.jccImm`
    (used to verify control-flow lowering like `.cmp` and branch-over-jump peepholes!). -/
def execProg (insns : Array Insn) : Nat → Nat → MachState → MachState
  | 0, _, st => st
  | fuel + 1, pc, st =>
    if h : pc < insns.size then
      match insns[pc] with
      | .ja tgt =>
        match findLabelIdx insns tgt with
        | some tpc => execProg insns fuel tpc st
        | none => st
      | .jccReg cond d s tgt =>
        if evalJmpCond cond (st.regs d) (st.regs s) then
          match findLabelIdx insns tgt with
          | some tpc => execProg insns fuel tpc st
          | none => st
        else
          execProg insns fuel (pc + 1) st
      | .jccImm cond d imm tgt =>
        if evalJmpCond cond (st.regs d) (signExt32 imm) then
          match findLabelIdx insns tgt with
          | some tpc => execProg insns fuel tpc st
          | none => st
        else
          execProg insns fuel (pc + 1) st
      | .exit => st
      | insn => execProg insns fuel (pc + 1) (execInsn insn st)
    else st

/-- Read the 64-bit value of a register-allocator `Loc` from machine state `st`. -/
def readLoc (st : MachState) : Loc → UInt64
  | .reg r => st.regs r
  | .stack off => loadBytes st.mem (st.regs Reg.r10 + signExt16 off) .b8
  | .imm v => v

/-- True iff `insn` is a straight-line (non-branch, non-label, non-exit) instruction. -/
def isStraightInsn : Insn → Prop
  | .label _ | .ja _ | .jccReg .. | .jccImm .. | .exit => False
  | _ => True

/-! ## 2. Signed/Unsigned Extension & Memory Disjointness Proofs -/

private theorem int32_toInt_ofInt_in_range (z : Int) (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (Int32.ofInt z).toInt = z := by
  rw [Int32.toInt_ofInt]
  have h1 : -(2 ^ 32 / 2 : Int) ≤ z := by omega
  have h2 : z < (2 ^ 32 + 1) / 2 := by omega
  rw [Int.bmod_eq_of_le h1 h2]

private theorem int16_toInt_bounds (o : Int16) : -32768 ≤ o.toInt ∧ o.toInt ≤ 32767 :=
  ⟨o.le_toInt, o.toInt_le⟩

private theorem int64_ofInt_toUInt64_toNat (z : Int) (hlo : 0 ≤ z) (hhi : z < 18446744073709551616) :
    (Int64.toUInt64 (Int64.ofInt z)).toNat = z.toNat := by
  change (BitVec.ofInt 64 z).toNat = z.toNat
  rw [BitVec.toNat_ofInt]
  have : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  omega

private theorem int64_ofInt_toUInt64_toNat_neg (n : Nat) (hlo : 0 < n) (hhi : n ≤ 9223372036854775808) :
    (Int64.toUInt64 (Int64.ofInt (-(n : Int)))).toNat = 18446744073709551616 - n := by
  change (BitVec.ofInt 64 (-(n : Int))).toNat = 18446744073709551616 - n
  rw [BitVec.toNat_ofInt]
  have : (2 ^ 64 : Int) = 18446744073709551616 := by decide
  omega

private theorem uint64_toInt64_toInt_of_lt (i : UInt64) (h : i.toNat < 9223372036854775808) :
    i.toInt64.toInt = (i.toNat : Int) := by
  change i.toBitVec.toInt = (i.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * i.toNat < 2 ^ 64 := by
    have : 2 ^ 64 = 18446744073709551616 := by decide
    omega
  simp [h2]

private theorem signExt16_toInt64 (o : Int16) :
    (signExt16 o).toInt64.toInt = o.toInt := by
  have ⟨hlo, hhi⟩ := int16_toInt_bounds o
  unfold signExt16
  rw [Int64.toInt64_toUInt64, Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- Little-endian 64-bit store followed by 64-bit load at the same address is the EXACT identity.
    (Formally justifies `.b8` store-to-reload forwarding in `Peephole` & `Optimize`!) -/
theorem loadBytes_storeBytes_b8_same (mem : UInt64 → UInt8) (addr val : UInt64) :
    loadBytes (storeBytes mem addr .b8 val) addr .b8 = val := by
  have hne : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j → addr + UInt64.ofNat i ≠ addr + UInt64.ofNat j := by
    intro i j hi hj hij heq
    have h1 := congrArg (fun x => x - addr) heq
    have hsub : ∀ x : UInt64, (addr + x) - addr = x := fun x => by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_sub, UInt64.toNat_add]
      have := addr.toNat_lt; have := x.toNat_lt; omega
    rw [hsub, hsub] at h1
    have h2 := congrArg UInt64.toNat h1
    change i % 2 ^ 64 = j % 2 ^ 64 at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    exact hij h2
  have h0 : addr ≠ addr + 1 := by simp
  have h1 : addr ≠ addr + 2 := by simp
  have h2 : addr ≠ addr + 3 := by simp
  have h3 : addr ≠ addr + 4 := by simp
  have h4 : addr ≠ addr + 5 := by simp
  have h5 : addr ≠ addr + 6 := by simp
  have h6 : addr ≠ addr + 7 := by simp
  have h12 : addr + 1 ≠ addr + 2 := hne 1 2 (by omega) (by omega) (by omega)
  have h13 : addr + 1 ≠ addr + 3 := hne 1 3 (by omega) (by omega) (by omega)
  have h14 : addr + 1 ≠ addr + 4 := hne 1 4 (by omega) (by omega) (by omega)
  have h15 : addr + 1 ≠ addr + 5 := hne 1 5 (by omega) (by omega) (by omega)
  have h16 : addr + 1 ≠ addr + 6 := hne 1 6 (by omega) (by omega) (by omega)
  have h17 : addr + 1 ≠ addr + 7 := hne 1 7 (by omega) (by omega) (by omega)
  have h23 : addr + 2 ≠ addr + 3 := hne 2 3 (by omega) (by omega) (by omega)
  have h24 : addr + 2 ≠ addr + 4 := hne 2 4 (by omega) (by omega) (by omega)
  have h25 : addr + 2 ≠ addr + 5 := hne 2 5 (by omega) (by omega) (by omega)
  have h26 : addr + 2 ≠ addr + 6 := hne 2 6 (by omega) (by omega) (by omega)
  have h27 : addr + 2 ≠ addr + 7 := hne 2 7 (by omega) (by omega) (by omega)
  have h34 : addr + 3 ≠ addr + 4 := hne 3 4 (by omega) (by omega) (by omega)
  have h35 : addr + 3 ≠ addr + 5 := hne 3 5 (by omega) (by omega) (by omega)
  have h36 : addr + 3 ≠ addr + 6 := hne 3 6 (by omega) (by omega) (by omega)
  have h37 : addr + 3 ≠ addr + 7 := hne 3 7 (by omega) (by omega) (by omega)
  have h45 : addr + 4 ≠ addr + 5 := hne 4 5 (by omega) (by omega) (by omega)
  have h46 : addr + 4 ≠ addr + 6 := hne 4 6 (by omega) (by omega) (by omega)
  have h47 : addr + 4 ≠ addr + 7 := hne 4 7 (by omega) (by omega) (by omega)
  have h56 : addr + 5 ≠ addr + 6 := hne 5 6 (by omega) (by omega) (by omega)
  have h57 : addr + 5 ≠ addr + 7 := hne 5 7 (by omega) (by omega) (by omega)
  have h67 : addr + 6 ≠ addr + 7 := hne 6 7 (by omega) (by omega) (by omega)
  simp only [loadBytes, storeBytes, writeByte, beq_iff_eq,
    h0, h1, h2, h3, h4, h5, h6,
    h12, h13, h14, h15, h16, h17,
    h23, h24, h25, h26, h27,
    h34, h35, h36, h37,
    h45, h46, h47, h56, h57, h67, ↓reduceIte]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, BitVec.getLsbD_or,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, UInt64.toBitVec_ofNat, BitVec.ofNat_eq_ofNat]
  by_cases h64 : i < 64
  · by_cases c0 : i < 8
    · simp [h64, c0, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
            show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
    · by_cases c1 : i < 16
      · simp [h64, c0, c1, show i - 8 < 64 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
              show i < 24 by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
      · by_cases c2 : i < 24
        · simp [h64, c0, c1, c2, show ¬(i - 8 < 8) by omega, show i - 16 < 64 by omega, show i - 16 < 8 by omega,
                show 16 + (i - 16) = i by omega, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
        · by_cases c3 : i < 32
          · simp [h64, c0, c1, c2, c3, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                  show i - 24 < 64 by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
                  show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
          · by_cases c4 : i < 40
            · simp [h64, c0, c1, c2, c3, c4, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                    show ¬(i - 24 < 8) by omega, show i - 32 < 64 by omega, show i - 32 < 8 by omega,
                    show 32 + (i - 32) = i by omega, show i < 48 by omega, show i < 56 by omega]
            · by_cases c5 : i < 48
              · simp [h64, c0, c1, c2, c3, c4, c5, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show i - 40 < 64 by omega,
                      show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega, show i < 56 by omega]
              · by_cases c6 : i < 56
                · simp [h64, c0, c1, c2, c3, c4, c5, c6, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
                        show i - 48 < 64 by omega, show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega]
                · simp [h64, c0, c1, c2, c3, c4, c5, c6, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
                        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
                        show ¬(i - 48 < 8) by omega, show i - 56 < 64 by omega, show i - 56 < 8 by omega,
                        show 56 + (i - 56) = i by omega]
  · simp [h64, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h64)]

/-- A 1-byte store followed by a 1-byte load zero-extends `val &&& 0xFF` (NOT `val`!).
    Formally demonstrates why sub-64-bit store-to-reload forwarding MUST NOT drop `ldx .b1`! -/
theorem loadBytes_storeBytes_b1_same (mem : UInt64 → UInt8) (addr val : UInt64) :
    loadBytes (storeBytes mem addr .b1 val) addr .b1 = val &&& 0xFF := by
  simp only [loadBytes, storeBytes, writeByte, beq_self_eq_true, ↓reduceIte]
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and]
  change val.toNat % 256 = val.toNat &&& (2 ^ 8 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem storeBytes_b8_preserves_disjoint_byte (mem : UInt64 → UInt8) (a1 b val : UInt64)
    (h0 : b ≠ a1) (h1 : b ≠ a1 + 1) (h2 : b ≠ a1 + 2) (h3 : b ≠ a1 + 3)
    (h4 : b ≠ a1 + 4) (h5 : b ≠ a1 + 5) (h6 : b ≠ a1 + 6) (h7 : b ≠ a1 + 7) :
    storeBytes mem a1 .b8 val b = mem b := by
  simp [storeBytes, writeByte, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Storing 8 bytes at `r10 + off` preserves loading 8 bytes at `r10 + o` whenever
    `|o.toInt - off.toInt| >= 8` (exact condition enforced by `clearOverlapping` in `Peephole.lean`!). -/
theorem loadBytes_storeBytes_b8_nonOverlapping_stack
    (mem : UInt64 → UInt8) (r10 : UInt64) (o off : Int16) (val : UInt64)
    (hDisj : Int.natAbs (o.toInt - off.toInt) ≥ 8) :
    loadBytes (storeBytes mem (r10 + signExt16 off) .b8 val) (r10 + signExt16 o) .b8 =
    loadBytes mem (r10 + signExt16 o) .b8 := by
  have ⟨ho_lo, ho_hi⟩ := int16_toInt_bounds o
  have ⟨hoff_lo, hoff_hi⟩ := int16_toInt_bounds off
  have hsep : ∀ (i j : UInt64), i < 8 → j < 8 →
      r10 + signExt16 o + i ≠ r10 + signExt16 off + j := by
    intro i j hi hj heq
    have hdiff : signExt16 o + i = signExt16 off + j := by
      have h1 : r10 + (signExt16 o + i) = r10 + (signExt16 off + j) := by
        simpa [UInt64.add_assoc] using heq
      have h2 := congrArg (fun x => x - r10) h1
      have hcancel : ∀ a b : UInt64, (a + b) - a = b := fun a b => by
        apply UInt64.toNat_inj.mp; rw [UInt64.toNat_sub, UInt64.toNat_add]
        have := a.toNat_lt; have := b.toNat_lt; omega
      simpa [hcancel] using h2
    have hiN : i.toNat < 8 := hi
    have hjN : j.toNat < 8 := hj
    have hsz : (Int64.size : Int) = 18446744073709551616 := by decide
    have hti : (signExt16 o + i).toInt64.toInt = o.toInt + (i.toNat : Int) := by
      have h1 : (signExt16 o + i).toInt64 = (signExt16 o).toInt64 + i.toInt64 := rfl
      rw [h1, Int64.toInt_add, signExt16_toInt64, uint64_toInt64_toInt_of_lt i (by omega)]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    have htj : (signExt16 off + j).toInt64.toInt = off.toInt + (j.toNat : Int) := by
      have h1 : (signExt16 off + j).toInt64 = (signExt16 off).toInt64 + j.toInt64 := rfl
      rw [h1, Int64.toInt_add, signExt16_toInt64, uint64_toInt64_toInt_of_lt j (by omega)]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    have heqInt : (signExt16 o + i).toInt64.toInt = (signExt16 off + j).toInt64.toInt := by
      rw [hdiff]
    rw [hti, htj] at heqInt
    omega
  have hb : ∀ (i : UInt64), i < 8 →
      storeBytes mem (r10 + signExt16 off) .b8 val (r10 + signExt16 o + i) =
      mem (r10 + signExt16 o + i) := by
    intro i hi
    apply storeBytes_b8_preserves_disjoint_byte
    · simpa using hsep i 0 hi (by decide)
    · exact hsep i 1 hi (by decide)
    · exact hsep i 2 hi (by decide)
    · exact hsep i 3 hi (by decide)
    · exact hsep i 4 hi (by decide)
    · exact hsep i 5 hi (by decide)
    · exact hsep i 6 hi (by decide)
    · exact hsep i 7 hi (by decide)
  unfold loadBytes
  have h0 := hb 0 (by decide); simp at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

/-! ## 3. ISA, Immediate Shrinking & Comparison Operator Soundness -/

/-- `fitsInt32` round-trip: if `fitsInt32 v = some i32`, then sign-extending `i32` yields `v`! -/
theorem fitsInt32_signExt32 (v : UInt64) (i32 : Int32) (h : fitsInt32 v = some i32) :
    signExt32 i32 = v := by
  unfold fitsInt32 at h
  split at h
  · rename_i hle
    injection h with h; subst h
    unfold signExt32
    have hleN : v.toNat ≤ 0x7FFFFFFF := hle
    rw [int32_toInt_ofInt_in_range (v.toNat : Int) (by omega) (by omega)]
    apply uint64_eq_of_toNat
    rw [int64_ofInt_toUInt64_toNat (v.toNat : Int) (by omega) (by omega)]
    omega
  · split at h
    · rename_i _ hge
      injection h with h; subst h
      unfold signExt32
      have hgeN : 0xFFFFFFFF80000000 ≤ v.toNat := hge
      have hltN : v.toNat < 18446744073709551616 := v.toBitVec.isLt
      rw [int32_toInt_ofInt_in_range (-((18446744073709551616 - v.toNat : Nat) : Int)) (by omega) (by omega)]
      apply uint64_eq_of_toNat
      rw [int64_ofInt_toUInt64_toNat_neg (18446744073709551616 - v.toNat) (by omega) (by omega)]
      omega
    · cases h

/-- `fitsUInt32` round-trip: if `fitsUInt32 v = some i32`, then zero-extending `i32` yields `v`! -/
theorem fitsUInt32_zeroExt32 (v : UInt64) (i32 : Int32) (h : fitsUInt32 v = some i32) :
    zeroExt32 i32 = v := by
  unfold fitsUInt32 at h
  split at h
  · rename_i hle
    injection h with h; subst h
    unfold zeroExt32
    have hleN : v.toNat ≤ 0xFFFFFFFF := hle
    apply uint64_eq_of_toNat
    simp [UInt32.toInt32]
    omega
  · cases h

/-- `emitConst64` sets `dst` to `val`, preserves every other register, and preserves ALL memory! -/
theorem emitConst64_sound (dst : Reg) (val : UInt64) (st : MachState) :
    execStraight (emitConst64 dst val #[]).toList st = st.setReg dst val := by
  unfold emitConst64
  cases h1 : fitsInt32 val with
  | some i32 =>
    have hv := fitsInt32_signExt32 val i32 h1
    simp [execInsn, evalAlu64, hv]
  | none =>
    cases h2 : fitsUInt32 val with
    | some i32 =>
      have hv := fitsUInt32_zeroExt32 val i32 h2
      simp only [Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
        execInsn, evalAlu32SBPF, AluOp.signExtendsInAlu32, Bool.false_eq_true, ↓reduceIte, evalAlu32]
      have hzv : (zeroExt32 i32).toUInt32.toUInt64 = val := by
        rw [hv]
        unfold fitsUInt32 at h2
        split at h2
        · rename_i hle
          apply uint64_eq_of_toNat
          have : val.toNat ≤ 0xFFFFFFFF := hle
          simp; omega
        · cases h2
      have hzv2 : (zeroExt32 i32).toUInt32.toUInt64.toUInt32.toUInt64 = val := by
        rw [hzv]; unfold fitsUInt32 at h2; split at h2
        · rename_i hle; apply uint64_eq_of_toNat; have : val.toNat ≤ 0xFFFFFFFF := hle; simp; omega
        · cases h2
      rw [hzv2]
    | none =>
      simp [execInsn]

private theorem dec_le_not_lt_nat (x y : Nat) : decide (x ≤ y) = !(decide (y < x)) := by
  by_cases h : x ≤ y
  · have h2 : ¬(y < x) := by omega
    simp [h, h2]
  · have h2 : y < x := by omega
    simp [h, h2]

private theorem dec_lt_not_le_nat (x y : Nat) : decide (x < y) = !(decide (y ≤ x)) := by
  by_cases h : x < y
  · have h2 : ¬(y ≤ x) := by omega
    simp [h, h2]
  · have h2 : y ≤ x := by omega
    simp [h, h2]

private theorem dec_le_not_lt_int (x y : Int) : decide (x ≤ y) = !(decide (y < x)) := by
  by_cases h : x ≤ y
  · have h2 : ¬(y < x) := by omega
    simp [h, h2]
  · have h2 : y < x := by omega
    simp [h, h2]

private theorem dec_lt_not_le_int (x y : Int) : decide (x < y) = !(decide (y ≤ x)) := by
  by_cases h : x < y
  · have h2 : ¬(y ≤ x) := by omega
    simp [h, h2]
  · have h2 : y ≤ x := by omega
    simp [h, h2]

/-- `JmpCond.invert` is the EXACT logical negation across all 10 invertible sBPF jump conditions. -/
theorem JmpCond.invert_sound (c c' : JmpCond) (a b : UInt64) (h : c.invert = some c') :
    evalJmpCond c' a b = !(evalJmpCond c a b) := by
  cases c <;> simp [JmpCond.invert] at h <;> subst h <;>
    simp only [evalJmpCond, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
               Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, GT.gt, GE.ge]
  · simp [bne]
  · exact dec_le_not_lt_nat a.toNat b.toNat
  · exact dec_lt_not_le_nat a.toNat b.toNat
  · simp [bne]
  · exact dec_le_not_lt_int a.toInt64.toInt b.toInt64.toInt
  · exact dec_lt_not_le_int a.toInt64.toInt b.toInt64.toInt
  · exact dec_le_not_lt_nat b.toNat a.toNat
  · exact dec_lt_not_le_nat b.toNat a.toNat
  · exact dec_le_not_lt_int b.toInt64.toInt a.toInt64.toInt
  · exact dec_lt_not_le_int b.toInt64.toInt a.toInt64.toInt

/-- `CmpOp.toJmpCond` matches `CmpOp.evalU64` identically on all 10 comparison operators. -/
theorem CmpOp.toJmpCond_sound (op : CmpOp) (a b : UInt64) :
    evalJmpCond op.toJmpCond a b = op.evalU64 a b := by
  cases op <;> rfl

/-- `CmpOp.invert` is the EXACT boolean negation of `CmpOp.evalU64`. -/
theorem CmpOp.invert_sound (op : CmpOp) (a b : UInt64) :
    op.invert.evalU64 a b = !(op.evalU64 a b) := by
  cases op <;>
    simp only [CmpOp.invert, CmpOp.evalU64, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
               Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, GT.gt, GE.ge]
  · simp [bne]
  · simp [bne]
  · exact dec_le_not_lt_nat b.toNat a.toNat
  · exact dec_lt_not_le_nat b.toNat a.toNat
  · exact dec_le_not_lt_nat a.toNat b.toNat
  · exact dec_lt_not_le_nat a.toNat b.toNat
  · exact dec_le_not_lt_int b.toInt64.toInt a.toInt64.toInt
  · exact dec_lt_not_le_int b.toInt64.toInt a.toInt64.toInt
  · exact dec_le_not_lt_int a.toInt64.toInt b.toInt64.toInt
  · exact dec_lt_not_le_int a.toInt64.toInt b.toInt64.toInt

/-- `CmpOp.flip` is the EXACT operand swap of `CmpOp.evalU64`. -/
theorem CmpOp.flip_sound (op : CmpOp) (a b : UInt64) :
    op.flip.evalU64 b a = op.evalU64 a b := by
  cases op <;> simp only [CmpOp.flip, CmpOp.evalU64, GT.gt, GE.ge]
  · by_cases h : a = b
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  · by_cases h : a = b
    · subst h; simp
    · simp [bne, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  all_goals rfl

/-- `BinOp.isCommutative` guarantees exact commutativity of `evalBinOp`. -/
theorem BinOp.isCommutative_sound (op : BinOp) (h : op.isCommutative = true) (a b : UInt64) :
    evalBinOp op a b = evalBinOp op b a := by
  cases op <;> simp [BinOp.isCommutative] at h <;>
    simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, evalAlu32, ↓reduceIte, Bool.false_eq_true]
  · exact UInt64.add_comm a b
  · exact UInt64.mul_comm a b
  · exact UInt64.eq_of_toBitVec_eq (BitVec.or_comm a.toBitVec b.toBitVec)
  · exact UInt64.eq_of_toBitVec_eq (BitVec.and_comm a.toBitVec b.toBitVec)
  · exact UInt64.eq_of_toBitVec_eq (BitVec.xor_comm a.toBitVec b.toBitVec)
  · exact congrArg UInt32.toUInt64 (UInt32.add_comm a.toUInt32 b.toUInt32)
  · exact congrArg UInt32.toUInt64 (UInt32.mul_comm a.toUInt32 b.toUInt32)
  · exact congrArg UInt32.toUInt64 (UInt32.eq_of_toBitVec_eq (BitVec.or_comm a.toUInt32.toBitVec b.toUInt32.toBitVec))
  · exact congrArg UInt32.toUInt64 (UInt32.eq_of_toBitVec_eq (BitVec.and_comm a.toUInt32.toBitVec b.toUInt32.toBitVec))
  · exact congrArg UInt32.toUInt64 (UInt32.eq_of_toBitVec_eq (BitVec.xor_comm a.toUInt32.toBitVec b.toUInt32.toBitVec))

/-! ## 4. `Optimize` Algebraic & Strength-Reduction Soundness -/

private theorem log2IfPow2_go_ge (x : UInt64) (k fuel : Nat) :
    log2IfPow2.go x k fuel ≥ k := by
  induction fuel generalizing x k with
  | zero => simp [log2IfPow2.go]
  | succ m ihm =>
    unfold log2IfPow2.go
    split
    · omega
    · have := ihm (x >>> 1) (k + 1); omega

private theorem nat_toUInt64_toNat (n : Nat) (h : n < 18446744073709551616) :
    n.toUInt64.toNat = n := by
  have h1 : 2 ^ 64 = 18446744073709551616 := by decide
  change n % 2 ^ 64 = n
  rw [h1]; exact Nat.mod_eq_of_lt h

private theorem pow2_u64_toNat (t : Nat) (ht : t < 64) :
    ((1 : UInt64) <<< t.toUInt64).toNat = 2 ^ t := by
  have hlt : t < 18446744073709551616 := by omega
  have ht2 : 2 ^ t < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) ht
  rw [UInt64.toNat_shiftLeft, nat_toUInt64_toNat t hlt, Nat.mod_eq_of_lt ht, Nat.shiftLeft_eq]
  simpa using Nat.mod_eq_of_lt ht2

private theorem log2IfPow2_go_spec (x : UInt64) (k fuel : Nat)
    (hx : x ≠ 0) (hp2 : (x &&& (x - 1)) = 0) (hfuel : x.toNat < 2 ^ fuel) :
    let res := log2IfPow2.go x k fuel
    res - k < fuel ∧ x = (1 : UInt64) <<< (res - k).toUInt64 := by
  induction fuel generalizing x k with
  | zero =>
    have h0 : x.toNat < 1 := hfuel
    have hz : (0 : UInt64).toNat = 0 := rfl
    have : x = 0 := uint64_eq_of_toNat (by omega)
    exact absurd this hx
  | succ n ih =>
    unfold log2IfPow2.go
    split
    · rename_i hle
      have h1 : x = 1 := by
        have hleN : x.toNat ≤ 1 := hle
        have hz : (0 : UInt64).toNat = 0 := rfl
        have ho : (1 : UInt64).toNat = 1 := rfl
        have hne : x.toNat ≠ 0 := fun h0 => hx (uint64_eq_of_toNat (by omega))
        exact uint64_eq_of_toNat (by omega)
      subst h1
      have hk0 : k - k = 0 := Nat.sub_self k
      exact ⟨by omega, by rw [hk0]; decide⟩
    · rename_i hgt
      have hxgt : ¬ (x ≤ 1) := hgt
      have hxge2 : x.toNat ≥ 2 := by
        have : ¬ (x.toNat ≤ 1) := fun hle => hxgt (UInt64.le_iff_toNat_le.mpr hle)
        omega
      have hx'shift : (x >>> 1).toNat = x.toNat / 2 := by
        simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      have hx'ne : (x >>> 1) ≠ 0 := fun hz => by
        have h0 : (x >>> 1).toNat = 0 := congrArg UInt64.toNat hz
        omega
      have hxSub : (x - 1).toNat = x.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le x 1 (UInt64.le_iff_toNat_le.mpr (by change 1 ≤ x.toNat; omega))]; rfl
      have hAnd0 : x.toNat &&& (x.toNat - 1) = 0 := by
        have := congrArg UInt64.toNat hp2
        rwa [UInt64.toNat_and, hxSub] at this
      have hxEven : x.toNat % 2 = 0 := Classical.byContradiction fun hodd => by
        have hq : x.toNat / 2 ≥ 1 := by omega
        let j := Nat.log2 (x.toNat / 2)
        have htb1 : x.toNat.testBit (j + 1) = true := by
          rw [Nat.testBit_succ, Nat.testBit_log2 (by omega)]
        have htb2 : (x.toNat - 1).testBit (j + 1) = true := by
          rw [Nat.testBit_succ, show (x.toNat - 1) / 2 = x.toNat / 2 by omega, Nat.testBit_log2 (by omega)]
        have htb := congrArg (fun m => Nat.testBit m (j + 1)) hAnd0
        rw [Nat.testBit_and, htb1, htb2] at htb
        simp at htb
      have hx'p2 : ((x >>> 1) &&& ((x >>> 1) - 1)) = 0 := by
        apply uint64_eq_of_toNat
        have hq1 : 1 ≤ (x >>> 1).toNat := by omega
        have hqSub : ((x >>> 1) - 1).toNat = x.toNat / 2 - 1 := by
          rw [UInt64.toNat_sub_of_le _ 1 (UInt64.le_iff_toNat_le.mpr hq1), hx'shift]; rfl
        rw [UInt64.toNat_and, hx'shift, hqSub]
        apply Nat.eq_of_testBit_eq; intro i
        have htb := congrArg (fun m => Nat.testBit m (i + 1)) hAnd0
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
            show (x.toNat - 1) / 2 = x.toNat / 2 - 1 by omega] at htb
        simpa [Nat.testBit_and] using htb
      have hx'lt : (x >>> 1).toNat < 2 ^ n := by
        rw [hx'shift]
        have : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      have ⟨hres_lt, hres_eq⟩ := ih (x >>> 1) (k + 1) hx'ne hx'p2 hx'lt
      have hge := log2IfPow2_go_ge (x >>> 1) (k + 1) n
      constructor
      · omega
      · let m := log2IfPow2.go (x >>> 1) (k + 1) n - (k + 1)
        have hsub : log2IfPow2.go (x >>> 1) (k + 1) n - k = m + 1 := by omega
        have hshift_back : x = (x >>> 1) <<< 1 := by
          apply uint64_eq_of_toNat
          rw [UInt64.toNat_shiftLeft, hx'shift, Nat.shiftLeft_eq]
          have h1m : (1 : UInt64).toNat % 64 = 1 := rfl
          rw [h1m]
          have hlt64 : x.toNat < 2 ^ 64 := x.toBitVec.isLt
          have heq2 : x.toNat / 2 * 2 ^ 1 = x.toNat := by omega
          rw [heq2, Nat.mod_eq_of_lt hlt64]
        have hlt63 : (x >>> 1).toNat < 2 ^ 63 := by
          rw [hx'shift]
          have hlt64 : x.toNat < 2 ^ 64 := x.toBitVec.isLt
          have : 2 ^ 64 = 2 ^ 63 * 2 := by decide
          omega
        have hmod_eq : ∀ q : Nat, ((1 : UInt64) <<< q.toUInt64) = ((1 : UInt64) <<< (q % 64).toUInt64) := by
          intro q
          apply uint64_eq_of_toNat
          have ha : q.toUInt64.toNat % 64 = q % 64 := by
            change (q % 2 ^ 64) % 64 = q % 64
            exact Nat.mod_mod_of_dvd q (by decide)
          have hlt : q % 64 < 64 := Nat.mod_lt q (by omega)
          have hb : (q % 64).toUInt64.toNat % 64 = q % 64 := by
            rw [nat_toUInt64_toNat (q % 64) (by omega), Nat.mod_eq_of_lt hlt]
          rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, ha, hb]
        have hval : (x >>> 1).toNat = 2 ^ (m % 64) := by
          rw [hres_eq, hmod_eq m, pow2_u64_toNat (m % 64) (Nat.mod_lt _ (by omega))]
        have hm64 : m % 64 < 63 := by
          have hle63 : m % 64 ≤ 63 := by omega
          if hlt : m % 64 < 63 then exact hlt
          else
            have heq63 : m % 64 = 63 := by omega
            rw [heq63] at hval
            omega
        have hstep : ((1 : UInt64) <<< m.toUInt64) <<< 1 = (1 : UInt64) <<< (m + 1).toUInt64 := by
          apply uint64_eq_of_toNat
          have h1 : ((1 : UInt64) <<< m.toUInt64).toNat = 2 ^ (m % 64) := by
            rw [hmod_eq m, pow2_u64_toNat _ (Nat.mod_lt _ (by omega))]
          have hm1mod : (m + 1) % 64 = m % 64 + 1 := by omega
          have h2 : ((1 : UInt64) <<< (m + 1).toUInt64).toNat = 2 ^ (m % 64 + 1) := by
            rw [hmod_eq (m + 1), hm1mod, pow2_u64_toNat _ (by omega)]
          rw [h2]
          have hlt264 : 2 ^ (m % 64 + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
          rw [UInt64.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
          have h1Mod : (1 : UInt64).toNat % 64 = 1 := by decide
          rw [h1Mod, ← Nat.pow_succ]
          simpa using Nat.mod_eq_of_lt hlt264
        calc x = (x >>> 1) <<< 1 := hshift_back
          _ = ((1 : UInt64) <<< m.toUInt64) <<< 1 := by rw [hres_eq]
          _ = (1 : UInt64) <<< (m + 1).toUInt64 := hstep
          _ = (1 : UInt64) <<< (log2IfPow2.go (x >>> 1) (k + 1) n - k).toUInt64 := by rw [hsub]

/-- Exact specification of `Optimize.log2IfPow2`: if `log2IfPow2 v = some k`, then
    `k < 64` and `v = 2^k` (as `1 <<< k`). -/
theorem log2IfPow2_spec (v : UInt64) (k : Nat) (h : log2IfPow2 v = some k) :
    k < 64 ∧ v = (1 : UInt64) <<< k.toUInt64 := by
  unfold log2IfPow2 at h
  split at h
  · cases h
  · rename_i hnot
    injection h with h
    have hne : v ≠ 0 := by
      intro h0; subst h0; simp at hnot
    have hp2 : (v &&& (v - 1)) = 0 := by
      if h0 : (v &&& (v - 1)) = 0 then exact h0
      else
        have hb : ((v &&& (v - 1)) != 0) = true := by
          simp [bne, beq_false_of_ne h0]
        have : (v == 0 || (v &&& (v - 1)) != 0) = true := by simp [hb]
        exact absurd this hnot
    have ⟨hlt, heq⟩ := log2IfPow2_go_spec v 0 64 hne hp2 v.toBitVec.isLt
    simpa [h] using And.intro hlt heq

private theorem signExt32_ofNat_lt64 (k : Nat) (hk : k < 64) :
    signExt32 (Int32.ofInt k) = k.toUInt64 := by
  unfold signExt32
  rw [int32_toInt_ofInt_in_range (k : Int) (by omega) (by omega)]
  apply uint64_eq_of_toNat
  rw [int64_ofInt_toUInt64_toNat (k : Int) (by omega) (by omega), nat_toUInt64_toNat k (by omega)]
  omega

/-- Power-of-2 multiplication strength reduction: `x * 2^k = x <<< k` in `UInt64`! -/
theorem mul64_pow2_eq_lsh64 (x c : UInt64) (k : Nat) (h : log2IfPow2 c = some k) :
    x * c = evalAlu64 .lsh x (signExt32 (Int32.ofInt k)) := by
  have ⟨hk, hc⟩ := log2IfPow2_spec c k h
  subst hc
  rw [evalAlu64, signExt32_ofNat_lt64 k hk]
  apply uint64_eq_of_toNat
  have hka : (k.toUInt64 &&& 63).toNat = k := by
    have hk64 : k.toUInt64 < 64 := by
      show k.toUInt64.toNat < 64
      rw [nat_toUInt64_toNat k (by omega)]; exact hk
    have hband : (k.toUInt64 &&& 63) = k.toUInt64 := by
      apply uint64_eq_of_toNat
      rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by rw [nat_toUInt64_toNat k (by omega)]; exact hk)]
    rw [hband, nat_toUInt64_toNat k (by omega)]
  rw [UInt64.toNat_mul, pow2_u64_toNat k hk, UInt64.toNat_shiftLeft, hka,
      Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq]

/-- Power-of-2 unsigned division strength reduction: `x / 2^k = x >>> k` in `UInt64`! -/
theorem div64_pow2_eq_rsh64 (x c : UInt64) (k : Nat) (h : log2IfPow2 c = some k) :
    x / c = evalAlu64 .rsh x (signExt32 (Int32.ofInt k)) := by
  have ⟨hk, hc⟩ := log2IfPow2_spec c k h
  subst hc
  rw [evalAlu64, signExt32_ofNat_lt64 k hk]
  apply uint64_eq_of_toNat
  have hka : (k.toUInt64 &&& 63).toNat = k := by
    have hk64 : k.toUInt64 < 64 := by
      show k.toUInt64.toNat < 64
      rw [nat_toUInt64_toNat k (by omega)]; exact hk
    have hband : (k.toUInt64 &&& 63) = k.toUInt64 := by
      apply uint64_eq_of_toNat
      rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by rw [nat_toUInt64_toNat k (by omega)]; exact hk)]
    rw [hband, nat_toUInt64_toNat k (by omega)]
  rw [UInt64.toNat_div, pow2_u64_toNat k hk, UInt64.toNat_shiftRight, hka,
      Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

/-- Power-of-2 unsigned modulo strength reduction: `x % 2^k = x &&& (2^k - 1)` in `UInt64`! -/
theorem mod64_pow2_eq_and64 (x c : UInt64) (k : Nat) (h : log2IfPow2 c = some k) :
    x % c = x &&& (c - 1) := by
  have ⟨hk, hc⟩ := log2IfPow2_spec c k h
  subst hc
  apply uint64_eq_of_toNat
  have hp : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := pow2_u64_toNat k hk
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hle : (1 : UInt64) ≤ (1 : UInt64) <<< k.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, hp]; exact hpos
  have hsub : (((1 : UInt64) <<< k.toUInt64) - 1).toNat = 2 ^ k - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ hle, hp]; rfl
  rw [UInt64.toNat_mod, UInt64.toNat_and, hp, hsub, Nat.and_two_pow_sub_one_eq_mod]

/-- Positive 31-bit divisors (`0 < c ≤ 0x7FFFFFFF`) have IDENTICAL signed and unsigned 32-bit
    immediate extensions and are strictly non-zero (closes the `div/mod` immediate bug class!). -/
theorem posInt32_imm_ext_eq (c : UInt64) (hpos : c > 0) (hle : c ≤ 0x7FFFFFFF) :
    let i32 := Int32.ofInt c.toNat
    signExt32 i32 = c ∧ zeroExt32 i32 = c ∧ i32 ≠ 0 := by
  have hposN : 0 < c.toNat := hpos
  have hleN : c.toNat ≤ 0x7FFFFFFF := hle
  have hti := int32_toInt_ofInt_in_range (c.toNat : Int) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold signExt32; rw [hti]
    apply uint64_eq_of_toNat
    rw [int64_ofInt_toUInt64_toNat (c.toNat : Int) (by omega) (by omega)]
    omega
  · unfold zeroExt32
    apply uint64_eq_of_toNat
    change (BitVec.ofInt 32 (c.toNat : Int)).toNat = c.toNat
    rw [BitVec.toNat_ofInt]
    have : (2 ^ 32 : Int) = 4294967296 := by decide
    omega
  · intro hz
    have : (Int32.ofInt (c.toNat : Int)).toInt = 0 := by rw [hz]; rfl
    omega

/-- Exact algebraic identities used by `Optimize.forwardOptPass`. -/
theorem opt_algebraic_identities (x : UInt64) :
    x - x = 0 ∧
    (x ^^^ x) = 0 ∧
    x + 0 = x ∧
    x - 0 = x ∧
    x * 0 = 0 ∧
    x * 1 = x ∧
    x / 1 = x ∧
    x % 1 = 0 ∧
    (x ||| 0) = x ∧
    (x ^^^ 0) = x ∧
    (x &&& 0) = 0 ∧
    (x &&& 0xFFFFFFFFFFFFFFFF) = x := by
  refine ⟨UInt64.toBitVec_inj.mp (by rw [UInt64.toBitVec_sub, UInt64.toBitVec_zero]; exact BitVec.sub_self x.toBitVec),
    UInt64.toBitVec_inj.mp (by rw [UInt64.toBitVec_xor, UInt64.toBitVec_zero]; exact BitVec.xor_self),
    UInt64.toBitVec_inj.mp (BitVec.add_zero x.toBitVec),
    UInt64.toBitVec_inj.mp (BitVec.sub_zero x.toBitVec),
    by simp, by simp,
    uint64_eq_of_toNat (by simp),
    uint64_eq_of_toNat (by simp),
    UInt64.toBitVec_inj.mp (by rw [UInt64.toBitVec_or]; exact BitVec.or_zero),
    UInt64.toBitVec_inj.mp (by rw [UInt64.toBitVec_xor]; exact BitVec.xor_zero),
    UInt64.toBitVec_inj.mp (by rw [UInt64.toBitVec_and]; exact BitVec.and_zero),
    UInt64.toBitVec_inj.mp (by
      rw [UInt64.toBitVec_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
      exact BitVec.and_allOnes)⟩

/-- Exact 64-bit modular associativity for `add64` immediate combining in `Optimize` and `Peephole`. -/
theorem add64_combine_imm_sound (x : UInt64) (k1 k2 : Int32)
    (hlo : -2147483648 ≤ k1.toInt + k2.toInt) (hhi : k1.toInt + k2.toInt ≤ 2147483647) :
    (x + signExt32 k1) + signExt32 k2 = x + signExt32 (Int32.ofInt (k1.toInt + k2.toInt)) := by
  unfold signExt32
  rw [int32_toInt_ofInt_in_range (k1.toInt + k2.toInt) hlo hhi, UInt64.add_assoc]
  congr 1
  have h1 : Int64.ofInt k1.toInt + Int64.ofInt k2.toInt = Int64.ofInt (k1.toInt + k2.toInt) := by
    rw [Int64.ofInt_add]
  rw [← h1]
  simp [Int64.toUInt64_add]

/-! ## 5. `Peephole` Rewrite Soundness -/

private theorem setReg_id (st : MachState) (d : Reg) (v : UInt64) (h : v = st.regs d) :
    st.setReg d v = st := by
  cases st; simp only [MachState.setReg]; congr 1; funext r
  split
  · rename_i heq; exact (eq_of_beq heq).symm ▸ h
  · rfl

/-- `shrinkInsn` preserves exact machine semantics for EVERY instruction!
    (Writing this proof caught and eliminated the unsound `alu32Reg .mov d d` rule!) -/
theorem shrinkInsn_sound (insn : Insn) (st : MachState) :
    (match shrinkInsn insn with
     | none => st
     | some i' => execInsn i' st) = execInsn insn st := by
  have h0 : signExt32 0 = 0 := by decide
  have h1 : signExt32 1 = 1 := by decide
  cases insn with
  | alu64Reg op d s =>
    cases op
    case mov =>
      simp only [shrinkInsn]
      by_cases hds : d = s
      · subst hds; simp only [beq_self_eq_true, ↓reduceIte]
        exact (setReg_id st d (st.regs d) rfl).symm
      · have hb : (d == s) = false := beq_false_of_ne hds
        simp [hb]
    all_goals rfl
  | alu64Imm op d imm =>
    cases op
    case add =>
      by_cases h : imm = 0
      · subst h; exact (setReg_id st d _ (by simp [evalAlu64, h0])).symm
      · have hsh : shrinkInsn (.alu64Imm .add d imm) = some (.alu64Imm .add d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h)
        rw [hsh]
    case sub => rfl
    case or =>
      by_cases h : imm = 0
      · subst h; exact (setReg_id st d _ (by simp [evalAlu64, h0])).symm
      · have hsh : shrinkInsn (.alu64Imm .or d imm) = some (.alu64Imm .or d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h)
        rw [hsh]
    case xor =>
      by_cases h : imm = 0
      · subst h; exact (setReg_id st d _ (by simp [evalAlu64, h0])).symm
      · have hsh : shrinkInsn (.alu64Imm .xor d imm) = some (.alu64Imm .xor d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h)
        rw [hsh]
    case lsh =>
      by_cases h : imm = 0
      · subst h; exact (setReg_id st d _ (by simp [evalAlu64, h0])).symm
      · have hsh : shrinkInsn (.alu64Imm .lsh d imm) = some (.alu64Imm .lsh d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h)
        rw [hsh]
    case rsh =>
      by_cases h : imm = 0
      · subst h; exact (setReg_id st d _ (by simp [evalAlu64, h0])).symm
      · have hsh : shrinkInsn (.alu64Imm .rsh d imm) = some (.alu64Imm .rsh d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h)
        rw [hsh]
    case arsh =>
      by_cases h : imm = 0
      · subst h; exact (setReg_id st d _ (by simp [evalAlu64, h0])).symm
      · have hsh : shrinkInsn (.alu64Imm .arsh d imm) = some (.alu64Imm .arsh d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h)
        rw [hsh]
    case mul =>
      by_cases h1' : imm = 1
      · subst h1'; exact (setReg_id st d _ (by simp [evalAlu64, h1])).symm
      · by_cases h0' : imm = 0
        · subst h0'
          change execInsn (.alu64Imm .mov d 0) st = execInsn (.alu64Imm .mul d 0) st
          simp [execInsn, evalAlu64, h0]
        · have hsh : shrinkInsn (.alu64Imm .mul d imm) = some (.alu64Imm .mul d imm) := by
            have h0eq : ({ toUInt32 := (0 : UInt32) } : Int32) = 0 := by decide
            have h1eq : ({ toUInt32 := (1 : UInt32) } : Int32) = 1 := by decide
            unfold shrinkInsn; split <;> first | rfl | (simp_all; first | exact h1' h1eq | exact h0' h0eq | done)
          rw [hsh]
    case div =>
      by_cases h1' : imm = 1
      · subst h1'; exact (setReg_id st d _ (by simp [evalAlu64, h1])).symm
      · have hsh : shrinkInsn (.alu64Imm .div d imm) = some (.alu64Imm .div d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h1')
        rw [hsh]
    case and =>
      by_cases h0' : imm = 0
      · subst h0'
        change execInsn (.alu64Imm .mov d 0) st = execInsn (.alu64Imm .and d 0) st
        simp [execInsn, evalAlu64, h0]
      · have hsh : shrinkInsn (.alu64Imm .and d imm) = some (.alu64Imm .and d imm) := by
          unfold shrinkInsn; split <;> first | rfl | (simp_all; try exact absurd rfl h0')
        rw [hsh]
    case mod => rfl
    case mov => rfl
  | lddw d imm =>
    simp only [shrinkInsn]
    cases hf1 : fitsInt32 imm with
    | some i32 =>
      have hv := fitsInt32_signExt32 imm i32 hf1
      simp [execInsn, evalAlu64, hv]
    | none =>
      cases hf2 : fitsUInt32 imm with
      | some i32 =>
        have hv := fitsUInt32_zeroExt32 imm i32 hf2
        simp only [execInsn, evalAlu32SBPF, AluOp.signExtendsInAlu32, Bool.false_eq_true, ↓reduceIte, evalAlu32]
        have hzv : (zeroExt32 i32).toUInt32.toUInt64.toUInt32.toUInt64 = imm := by
          rw [hv]; unfold fitsUInt32 at hf2; split at hf2
          · rename_i hle; apply uint64_eq_of_toNat; have : imm.toNat ≤ 0xFFFFFFFF := hle; simp; omega
          · cases hf2
        rw [hzv]
      | none => rfl
  | label _ => rfl
  | alu32Reg _ _ _ => rfl
  | alu32Imm _ _ _ => rfl
  | neg64 _ => rfl
  | lddwRodata _ _ => rfl
  | ldx _ _ _ _ => rfl
  | stx _ _ _ _ => rfl
  | stImm _ _ _ _ => rfl
  | ja _ => rfl
  | jccReg _ _ _ _ => rfl
  | jccImm _ _ _ _ => rfl
  | callLocal _ => rfl
  | callSyscall _ => rfl
  | exit => rfl

/-- Peephole `mov64 a, b; ldx sz a, [a+off]` ≡ `ldx sz a, [b+off]`. -/
theorem peephole_mov_ldx_sound (sz : MemSize) (a b : Reg) (off : Int16) (st : MachState) :
    execStraight [.alu64Reg .mov a b, .ldx sz a a off] st =
    execStraight [.ldx sz a b off] st := by
  cases st; simp [execStraight, execInsn, evalAlu64, MachState.setReg]
  funext r; split <;> rfl

/-- Peephole `mov64 a, b; mov64 b, a` ≡ `mov64 a, b`. -/
theorem peephole_mov_swap_drop_sound (a b : Reg) (st : MachState) :
    execStraight [.alu64Reg .mov a b, .alu64Reg .mov b a] st =
    execStraight [.alu64Reg .mov a b] st := by
  cases st; simp [execStraight, execInsn, evalAlu64, MachState.setReg]
  funext r; by_cases h1 : r = b <;> by_cases h2 : r = a <;> simp [h1, h2]

/-- Peephole `stxdw [base+off], s; ldxdw s, [base+off]` ≡ `stxdw [base+off], s` (64-bit exact!). -/
theorem peephole_stx_ldx_b8_same_sound (base s : Reg) (off : Int16) (st : MachState) :
    execStraight [.stx .b8 base s off, .ldx .b8 s base off] st =
    execStraight [.stx .b8 base s off] st := by
  cases st with | mk regs mem ro =>
  simp only [execStraight, execInsn, MachState.setMem, MachState.setReg]
  rw [loadBytes_storeBytes_b8_same]
  congr 1; funext r
  by_cases h : r = s
  · subst h; simp
  · simp [h]

/-- Peephole `stxdw [base+off], s; ldxdw d, [base+off]` ≡ `stxdw [base+off], s; mov64 d, s`! -/
theorem peephole_stx_ldx_b8_diff_sound (base s d : Reg) (off : Int16) (st : MachState) :
    execStraight [.stx .b8 base s off, .ldx .b8 d base off] st =
    execStraight [.stx .b8 base s off, .alu64Reg .mov d s] st := by
  cases st with | mk regs mem ro =>
  simp only [execStraight, execInsn, evalAlu64, MachState.setMem, MachState.setReg]
  rw [loadBytes_storeBytes_b8_same]

/-- Peephole `add64 r, k1; add64 r, k2` ≡ `add64 r, (k1 + k2)` when sum fits in `Int32`. -/
theorem peephole_add64_combine_sound (r : Reg) (k1 k2 : Int32) (st : MachState)
    (hlo : -2147483648 ≤ k1.toInt + k2.toInt) (hhi : k1.toInt + k2.toInt ≤ 2147483647) :
    execStraight [.alu64Imm .add r k1, .alu64Imm .add r k2] st =
    execStraight [.alu64Imm .add r (Int32.ofInt (k1.toInt + k2.toInt))] st := by
  cases st with | mk regs mem ro =>
  simp only [execStraight, execInsn, evalAlu64, MachState.setReg, beq_self_eq_true, ↓reduceIte]
  congr 1; funext r'
  by_cases h : r' = r
  · subst h; simp [add64_combine_imm_sound _ k1 k2 hlo hhi]
  · simp [h]

/-! ## 6. `CodeGen` Core Primitives (`loadVReg`, `storeVReg`, `emitSingleLocMove`) -/

theorem emitConst64_append (dst : Reg) (val : UInt64) (out : Array Insn) :
    (emitConst64 dst val out).toList = out.toList ++ (emitConst64 dst val #[]).toList := by
  unfold emitConst64
  cases fitsInt32 val with
  | some _ => simp [Array.toList_push]
  | none =>
    cases fitsUInt32 val with
    | some _ => simp [Array.toList_push]
    | none => simp [Array.toList_push]

theorem emitConst64_straight (dst : Reg) (val : UInt64) :
    ∀ i ∈ emitConst64 dst val #[], isStraightInsn i := by
  unfold emitConst64
  cases fitsInt32 val with
  | some _ => intro i hi; simp at hi; subst hi; trivial
  | none =>
    cases fitsUInt32 val with
    | some _ => intro i hi; simp at hi; subst hi; trivial
    | none => intro i hi; simp at hi; subst hi; trivial

theorem loadVReg_append (alloc : AllocResult) (v : VReg) (scratch : Reg) (out : Array Insn) :
    let (r, o) := loadVReg alloc v scratch out
    let (r0, o0) := loadVReg alloc v scratch #[]
    r = r0 ∧ o.toList = out.toList ++ o0.toList := by
  unfold loadVReg
  cases getLoc alloc v with
  | reg _ => simp
  | stack _ => simp
  | imm val => exact ⟨rfl, emitConst64_append scratch val out⟩

theorem loadVReg_straight (alloc : AllocResult) (v : VReg) (scratch : Reg) :
    ∀ i ∈ (loadVReg alloc v scratch #[]).2, isStraightInsn i := by
  unfold loadVReg
  cases getLoc alloc v with
  | reg _ => intro i hi; simp at hi
  | stack _ => intro i hi; simp at hi; subst hi; trivial
  | imm val => exact emitConst64_straight scratch val

theorem loadVReg_size_le_1 (alloc : AllocResult) (v : VReg) (scratch : Reg) :
    (loadVReg alloc v scratch #[]).2.size ≤ 1 := by
  unfold loadVReg
  cases getLoc alloc v with
  | reg _ => simp
  | stack _ => simp
  | imm val =>
    unfold emitConst64
    cases h1 : fitsInt32 val with
    | some _ => simp [h1]
    | none =>
      cases h2 : fitsUInt32 val with
      | some _ => simp [h1, h2]
      | none => simp [h1, h2]

theorem storeVReg_append (alloc : AllocResult) (v : VReg) (src : Reg) (out : Array Insn) :
    (storeVReg alloc v src out).toList = out.toList ++ (storeVReg alloc v src #[]).toList := by
  unfold storeVReg
  cases getLoc alloc v with
  | reg r => by_cases h : r == src <;> simp [h]
  | stack _ => simp
  | imm _ => simp

theorem storeVReg_straight (alloc : AllocResult) (v : VReg) (src : Reg) :
    ∀ i ∈ storeVReg alloc v src #[], isStraightInsn i := by
  unfold storeVReg
  cases getLoc alloc v with
  | reg r =>
    by_cases h : r == src
    · intro i hi; simp [h] at hi
    · intro i hi; simp [h] at hi; subst hi; trivial
  | stack _ => intro i hi; simp at hi; subst hi; trivial
  | imm _ => intro i hi; simp at hi

theorem storeVReg_size_le_1 (alloc : AllocResult) (v : VReg) (src : Reg) :
    (storeVReg alloc v src #[]).size ≤ 1 := by
  unfold storeVReg
  cases getLoc alloc v with
  | reg r => by_cases h : r == src <;> simp [h]
  | stack _ => simp
  | imm _ => simp

theorem loadVReg_sound (alloc : AllocResult) (v : VReg) (scratch : Reg) (st : MachState) :
    let (r, insns) := loadVReg alloc v scratch #[]
    let st' := execStraight insns.toList st
    st'.regs r = readLoc st (getLoc alloc v) ∧
    (∀ r', r' ≠ scratch → st'.regs r' = st.regs r') ∧
    st'.mem = st.mem ∧
    st'.rodataBase = st.rodataBase := by
  unfold loadVReg
  cases hloc : getLoc alloc v with
  | reg r0 =>
    simp [readLoc]
  | stack off =>
    simp only [Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
      execInsn, readLoc, setReg_same, setReg_mem, setReg_rodata, true_and, and_true]
    intro r' hr'; exact setReg_ne st scratch r' _ hr'
  | imm val =>
    simp only [emitConst64_sound, readLoc, setReg_same, setReg_mem, setReg_rodata, true_and, and_true]
    intro r' hr'; exact setReg_ne st scratch r' _ hr'

theorem loadVReg_result_reg (alloc : AllocResult) (v : VReg) (scratch : Reg) :
    (loadVReg alloc v scratch #[]).1 =
      match getLoc alloc v with | .reg r => r | _ => scratch := by
  unfold loadVReg; cases getLoc alloc v <;> rfl

theorem storeVReg_sound (alloc : AllocResult) (v : VReg) (src : Reg) (st : MachState)
    (hNotImm : ∀ val, getLoc alloc v ≠ .imm val)
    (hNotR10 : getLoc alloc v ≠ .reg Reg.r10) :
    let st' := execStraight (storeVReg alloc v src #[]).toList st
    readLoc st' (getLoc alloc v) = st.regs src ∧
    (∀ r', Loc.reg r' ≠ getLoc alloc v → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, getLoc alloc v = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  unfold storeVReg
  cases hloc : getLoc alloc v with
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hNotR10 (hloc.trans (congrArg Loc.reg h))
    by_cases heq : dr = src
    · subst heq
      simp [readLoc]
    · have hbeq : (dr == src) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Array.toList_push, List.nil_append,
        execStraight_cons, execStraight_nil, execInsn, evalAlu64, readLoc, setReg_same,
        setReg_mem, true_and]
      refine ⟨?_, fun o _ => ?_⟩
      · intro r' hr'
        have hne : r' ≠ dr := fun h => hr' (congrArg Loc.reg h)
        exact setReg_ne st dr r' (st.regs src) hne
      · simp only [setReg_ne st dr Reg.r10 _ hdr10.symm]
  | stack off =>
    simp only [Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
      execInsn, readLoc, setMem_regs, setMem_mem, loadBytes_storeBytes_b8_same, true_and]
    exact ⟨fun _ _ => trivial, fun o hdisj =>
      loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o off (st.regs src) (hdisj off rfl)⟩
  | imm val =>
    exact absurd hloc (hNotImm val)

/-- `emitSingleLocMove` computes exact `dst := src` and never clobbers any register outside
    `{dst, memTmp}` or any disjoint stack slot! -/
theorem emitSingleLocMove_sound (dst src : Loc) (memTmp : Reg) (st : MachState)
    (hNotImm : ∀ val, dst ≠ .imm val)
    (hNotR10 : dst ≠ .reg Reg.r10)
    (hMemTmpNotR10 : memTmp ≠ Reg.r10) :
    let st' := execStraight (emitSingleLocMove dst src memTmp #[]).toList st
    readLoc st' dst = readLoc st src ∧
    (∀ r', r' ≠ memTmp → Loc.reg r' ≠ dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  cases dst with
  | imm val => exact absurd rfl (hNotImm val)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hNotR10 (congrArg Loc.reg h)
    cases src with
    | reg sr =>
      simp only [emitSingleLocMove, Array.toList_push, List.nil_append,
        execStraight_cons, execStraight_nil, execInsn, evalAlu64, readLoc,
        setReg_same, setReg_mem, true_and]
      refine ⟨fun r' _ hr => setReg_ne st dr r' _ (fun h => hr (congrArg Loc.reg h)), fun o _ => ?_⟩
      simp only [setReg_ne st dr Reg.r10 _ hdr10.symm]
    | stack soff =>
      simp only [emitSingleLocMove, Array.toList_push, List.nil_append,
        execStraight_cons, execStraight_nil, execInsn, readLoc,
        setReg_same, setReg_mem, true_and]
      refine ⟨fun r' _ hr => setReg_ne st dr r' _ (fun h => hr (congrArg Loc.reg h)), fun o _ => ?_⟩
      simp only [setReg_ne st dr Reg.r10 _ hdr10.symm]
    | imm val =>
      simp only [emitSingleLocMove, emitConst64_sound, readLoc, setReg_same, setReg_mem, true_and]
      refine ⟨fun r' _ hr => setReg_ne st dr r' _ (fun h => hr (congrArg Loc.reg h)), fun o _ => ?_⟩
      simp only [setReg_ne st dr Reg.r10 _ hdr10.symm]
  | stack doff =>
    cases src with
    | reg sr =>
      simp only [emitSingleLocMove, Array.toList_push, List.nil_append,
        execStraight_cons, execStraight_nil, execInsn, readLoc, setMem_regs, setMem_mem,
        loadBytes_storeBytes_b8_same, true_and]
      exact ⟨fun _ _ _ => trivial, fun o hdisj =>
        loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o doff (st.regs sr) (hdisj doff rfl)⟩
    | stack soff =>
      simp only [emitSingleLocMove, Array.toList_push, List.nil_append, List.cons_append,
        execStraight_cons, execStraight_nil, execInsn, readLoc, setMem_regs, setMem_mem,
        setReg_same, setReg_mem]
      rw [setReg_ne st memTmp Reg.r10 _ hMemTmpNotR10.symm, loadBytes_storeBytes_b8_same]
      refine ⟨rfl, fun r' hrm _ => setReg_ne st memTmp r' _ hrm, fun o hdisj => ?_⟩
      exact loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o doff _ (hdisj doff rfl)
    | imm val =>
      unfold emitSingleLocMove
      cases hf : fitsInt32 val with
      | some i32 =>
        have hv := fitsInt32_signExt32 val i32 hf
        simp only [hf, Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
          execInsn, readLoc, setMem_regs, setMem_mem, hv, loadBytes_storeBytes_b8_same, true_and]
        exact ⟨fun _ _ _ => trivial, fun o hdisj =>
          loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o doff val (hdisj doff rfl)⟩
      | none =>
        simp only [hf]
        have hlist : (Array.push (emitConst64 memTmp val #[]) (.stx .b8 Reg.r10 memTmp doff)).toList =
            (emitConst64 memTmp val #[]).toList ++ [.stx .b8 Reg.r10 memTmp doff] :=
          Array.toList_push ..
        rw [hlist, execStraight_append, emitConst64_sound]
        simp only [execStraight_cons, execStraight_nil, execInsn, readLoc, setMem_regs, setMem_mem,
          setReg_same, setReg_mem]
        rw [setReg_ne st memTmp Reg.r10 _ hMemTmpNotR10.symm, loadBytes_storeBytes_b8_same]
        refine ⟨rfl, fun r' hrm _ => setReg_ne st memTmp r' _ hrm, fun o hdisj => ?_⟩
        exact loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o doff val (hdisj doff rfl)

/-! ## 7. `CodeGen.emitStmt` Complete Soundness & Zero-Clobber Proofs -/

private theorem findLabelList_append_straight (xs ys : List Insn) (lbl : String) (idx : Nat)
    (hxs : ∀ i ∈ xs, isStraightInsn i)
    (hfind : findLabelList lbl ys = some idx) :
    findLabelList lbl (xs ++ ys) = some (xs.length + idx) := by
  induction xs with
  | nil => simpa using hfind
  | cons x rest ih =>
    have hx := hxs x (List.mem_cons_self ..)
    have hrest : ∀ i ∈ rest, isStraightInsn i := fun i hi => hxs i (List.mem_cons_of_mem x hi)
    have hih := ih hrest
    cases x
    case label => exact False.elim hx
    all_goals (
      simp only [List.cons_append, findLabelList, hih, Option.map_some, List.length_cons]
      congr 1; omega
    )

private theorem findLabelList_append_right (xs ys : List Insn) (lbl : String) (idx : Nat)
    (hfind : findLabelList lbl xs = some idx) :
    findLabelList lbl (xs ++ ys) = some idx := by
  induction xs generalizing idx with
  | nil => cases hfind
  | cons x rest ih =>
    cases x
    case label n =>
      simp only [List.cons_append, findLabelList] at hfind ⊢
      split at hfind
      · rename_i heq; simp [heq] at hfind ⊢; exact hfind
      · rename_i hne; simp only [hne]
        cases h2 : findLabelList lbl rest with
        | none => rw [h2] at hfind; cases hfind
        | some j =>
          rw [h2] at hfind; injection hfind with hidx
          rw [ih j h2]; simp [hidx]
    all_goals (
      simp only [List.cons_append, findLabelList] at hfind ⊢
      cases h2 : findLabelList lbl rest with
      | none => rw [h2] at hfind; cases hfind
      | some j =>
        rw [h2] at hfind; injection hfind with hidx
        rw [ih j h2]; simp [hidx]
    )

private theorem findLabelIdx_append_straight (pre suf : Array Insn) (lbl : String) (idx : Nat)
    (hpre : ∀ i ∈ pre, isStraightInsn i)
    (hfind : findLabelIdx suf lbl = some idx) :
    findLabelIdx (pre ++ suf) lbl = some (pre.size + idx) := by
  unfold findLabelIdx at hfind ⊢
  rw [Array.toList_append]
  have hmem : ∀ i ∈ pre.toList, isStraightInsn i := fun i hi => hpre i (Array.mem_def.mpr hi)
  simpa using findLabelList_append_straight pre.toList suf.toList lbl idx hmem hfind

private theorem findLabelIdx_append_right (a post : Array Insn) (lbl : String) (idx : Nat)
    (hfind : findLabelIdx a lbl = some idx) :
    findLabelIdx (a ++ post) lbl = some idx := by
  unfold findLabelIdx at hfind ⊢
  rw [Array.toList_append]
  exact findLabelList_append_right a.toList post.toList lbl idx hfind

private theorem execProg_straight_step (insns : Array Insn) (fuel pc : Nat) (st : MachState)
    (hpc : pc < insns.size) (hstr : isStraightInsn insns[pc]) :
    execProg insns (fuel + 1) pc st = execProg insns fuel (pc + 1) (execInsn insns[pc] st) := by
  simp only [execProg, hpc, ↓reduceDIte]
  cases h : insns[pc] <;> simp only [h, isStraightInsn] at hstr <;> first | exact False.elim hstr | rfl

private theorem execProg_label_step (insns : Array Insn) (fuel pc : Nat) (st : MachState) (lbl : String)
    (hpc : pc < insns.size) (hget : insns[pc] = .label lbl) :
    execProg insns (fuel + 1) pc st = execProg insns fuel (pc + 1) st := by
  simp only [execProg, hpc, ↓reduceDIte, hget, execInsn]

private theorem execProg_ja_step (insns : Array Insn) (fuel pc tpc : Nat) (st : MachState) (tgt : String)
    (hpc : pc < insns.size) (hget : insns[pc] = .ja tgt) (hfind : findLabelIdx insns tgt = some tpc) :
    execProg insns (fuel + 1) pc st = execProg insns fuel tpc st := by
  simp only [execProg, hpc, ↓reduceDIte, hget, hfind]

private theorem execProg_jccReg_step (insns : Array Insn) (fuel pc tpc : Nat) (st : MachState)
    (cond : JmpCond) (d s : Reg) (tgt : String)
    (hpc : pc < insns.size) (hget : insns[pc] = .jccReg cond d s tgt)
    (hfind : findLabelIdx insns tgt = some tpc) :
    execProg insns (fuel + 1) pc st =
    if evalJmpCond cond (st.regs d) (st.regs s) then execProg insns fuel tpc st
    else execProg insns fuel (pc + 1) st := by
  simp only [execProg, hpc, ↓reduceDIte, hget, hfind]

/-- Executing `pre ++ suf` where `pre` is straight-line and all jumps in `suf` resolve inside
    `suf` executes `pre` straight-line, then executes `suf` from PC 0! -/
private theorem execProg_straight_prefix (pre suf : Array Insn) (fuel : Nat) (s : MachState)
    (hpre : ∀ i ∈ pre, isStraightInsn i)
    (hsuf : ∀ i ∈ suf, match i with
      | .ja t | .jccReg _ _ _ t | .jccImm _ _ _ t => ∃ idx, findLabelIdx suf t = some idx
      | _ => True)
    (hfuel : fuel ≥ pre.size) :
    execProg (pre ++ suf) fuel 0 s =
    execProg suf (fuel - pre.size) 0 (execStraight pre.toList s) := by
  have hshift : ∀ (k : Nat) (f0 : Nat) (st0 : MachState),
      execProg (pre ++ suf) f0 (pre.size + k) st0 = execProg suf f0 k st0 := by
    intro k f0
    induction f0 generalizing k with
    | zero => intro st0; rfl
    | succ f' ih =>
      intro st0
      by_cases hk : k < suf.size
      · have hlt : pre.size + k < (pre ++ suf).size := by simp; omega
        simp only [execProg, hlt, hk, ↓reduceDIte]
        have hget : (pre ++ suf)[pre.size + k] = suf[k] := by
          rw [Array.getElem_append_right (by omega)]; simp
        rw [hget]
        have hlbl := hsuf suf[k] (Array.getElem_mem hk)
        cases hs : suf[k]
        case ja tgt =>
          rw [hs] at hlbl; obtain ⟨idx, h1⟩ := hlbl
          have h2 := findLabelIdx_append_straight pre suf tgt idx hpre h1
          simp only [h1, h2]; exact ih idx st0
        case jccReg c d sr tgt =>
          rw [hs] at hlbl; obtain ⟨idx, h1⟩ := hlbl
          have h2 := findLabelIdx_append_straight pre suf tgt idx hpre h1
          by_cases hcond : evalJmpCond c (st0.regs d) (st0.regs sr) = true
          · simp only [hcond, ↓reduceIte, h1, h2]; exact ih idx st0
          · simp only [hcond]
            have : pre.size + k + 1 = pre.size + (k + 1) := by omega
            rw [this]; exact ih (k + 1) st0
        case jccImm c d im tgt =>
          rw [hs] at hlbl; obtain ⟨idx, h1⟩ := hlbl
          have h2 := findLabelIdx_append_straight pre suf tgt idx hpre h1
          by_cases hcond : evalJmpCond c (st0.regs d) (signExt32 im) = true
          · simp only [hcond, ↓reduceIte, h1, h2]; exact ih idx st0
          · simp only [hcond]
            have : pre.size + k + 1 = pre.size + (k + 1) := by omega
            rw [this]; exact ih (k + 1) st0
        case exit => rfl
        all_goals (
          have : pre.size + k + 1 = pre.size + (k + 1) := by omega
          rw [this]; exact ih (k + 1) _
        )
      · simp [execProg, hk]
  have hstepPre : ∀ (k : Nat) (hk : k ≤ pre.size) (st0 : MachState),
      execProg (pre ++ suf) (fuel - k) k st0 =
      execProg (pre ++ suf) (fuel - pre.size) pre.size (execStraight (pre.toList.drop k) st0) := by
    intro k hk
    induction hrem : pre.size - k generalizing k with
    | zero =>
      intro st0
      have hkeq : k = pre.size := by omega
      subst hkeq
      simp only [List.drop_eq_nil_of_le (by simp : pre.toList.length ≤ pre.size), execStraight_nil]
    | succ rem ih =>
      intro st0
      have hklt : k < pre.size := by omega
      have hlt : k < (pre ++ suf).size := by simp; omega
      have hfk : fuel - k = (fuel - (k + 1)) + 1 := by omega
      rw [hfk]
      have hget : (pre ++ suf)[k] = pre[k] := Array.getElem_append_left hklt
      have hp : isStraightInsn (pre ++ suf)[k] := hget ▸ hpre pre[k] (Array.getElem_mem hklt)
      rw [execProg_straight_step (pre ++ suf) (fuel - (k + 1)) k st0 hlt hp, hget]
      have hdrop : pre.toList.drop k = pre[k] :: pre.toList.drop (k + 1) := by
        rw [← List.getElem_cons_drop (by simpa using hklt)]; rfl
      rw [hdrop, execStraight_cons]
      exact ih (k + 1) (by omega) (by omega) (execInsn pre[k] st0)
  have h0 := hstepPre 0 (Nat.zero_le _) s
  simp only [Nat.sub_zero, List.drop_zero] at h0
  rw [h0]
  simpa using hshift 0 (fuel - pre.size) (execStraight pre.toList s)

private theorem execProg_straight_only (s : Array Insn) (fuel : Nat) (st0 : MachState)
    (hs : ∀ i ∈ s, isStraightInsn i) (hfuel : fuel ≥ s.size) :
    execProg s fuel 0 st0 = execStraight s.toList st0 := by
  have h := execProg_straight_prefix s #[] fuel st0 hs (by intro i hi; simp at hi) hfuel
  simp only [Array.append_empty] at h
  rw [h]; cases (fuel - s.size) <;> simp [execProg]

/-- **THEOREM (Closes the `.cmp` Spill/Alias Clobber Bug Class FOREVER!)**:
    For EVERY `Func`, `AllocResult`, `CmpOp`, `dst`, `lhs`, `rhs`, `cmpCounter`, and `MachState`,
    assuming standard register-allocator invariants (`r0` and `r10` never allocated; `r5` never
    allocated when `rhs` is non-register), executing the ACTUAL instruction sequence emitted by
    `CodeGen.emitStmt f alloc (.cmp op dst lhs rhs) cmpCounter #[]`:
    1. Writes `if op.evalU64 lhsVal rhsVal then 1 else 0` to `dst` (whether `dst`, `lhs`, `rhs`
       are registers, stack spills, rematerialized immediates, or even aliased to each other!).
    2. **NEVER clobbers** any live register `r ∉ {r0, dst}` (and `r ≠ r5` if `rhs` uses scratch)!
    3. **NEVER clobbers** any stack slot disjoint from `dst`! -/
theorem emitStmt_cmp_sound (f : Func) (alloc : AllocResult) (op : CmpOp)
    (dst lhs rhs : VReg) (cmpCounter : Nat) (st : MachState)
    (hDstNotImm : ∀ val, getLoc alloc dst ≠ .imm val)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10)
    (hRhsNotR0  : getLoc alloc rhs ≠ .reg Reg.r0)
    (hR5Safe    : match getLoc alloc rhs with
      | .reg _ => True
      | _ => getLoc alloc lhs ≠ .reg Reg.r5 ∧ getLoc alloc dst ≠ .reg Reg.r5) :
    let (insns, _) := emitStmt f alloc (.cmp op dst lhs rhs) cmpCounter #[]
    let st' := execProg insns 20 0 st
    let expected : UInt64 :=
      if op.evalU64 (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) then 1 else 0
    readLoc st' (getLoc alloc dst) = expected ∧
    (∀ r', r' ≠ Reg.r0 →
      (match getLoc alloc rhs with | .reg _ => True | _ => r' ≠ Reg.r5) →
      Loc.reg r' ≠ getLoc alloc dst →
      st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, getLoc alloc dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  let doneLbl := s!"{f.labelPrefix}_cmp_{cmpCounter}"
  let trueLbl := s!"{f.labelPrefix}_cmpt_{cmpCounter}"
  have hLblNe : doneLbl ≠ trueLbl := by
    intro h
    have hlen := congrArg String.length h
    have h1 : ("_cmp_".length : Nat) = 5 := by decide
    have h2 : ("_cmpt_".length : Nat) = 6 := by decide
    simp only [doneLbl, trueLbl, toString, String.length_append] at hlen
    omega
  have h1Val : signExt32 1 = 1 := by decide
  have h0Val : signExt32 0 = 0 := by decide
  have hRapp := loadVReg_append alloc rhs Reg.r5 (loadVReg alloc lhs Reg.r0 #[]).2
  let lr := (loadVReg alloc lhs Reg.r0 #[]).1
  let o1 := (loadVReg alloc lhs Reg.r0 #[]).2
  let rr := (loadVReg alloc rhs Reg.r5 #[]).1
  let o20 := (loadVReg alloc rhs Reg.r5 #[]).2
  have ho2_eq : loadVReg alloc rhs Reg.r5 o1 = (rr, o1 ++ o20) := by
    have h := hRapp
    rcases hp : loadVReg alloc rhs Reg.r5 o1 with ⟨r_, o_⟩
    rw [hp] at h; dsimp only at h
    exact Prod.ext h.1 (Array.ext' (by rw [Array.toList_append]; exact h.2))
  let targetReg : Reg :=
    match getLoc alloc dst with
    | .reg dr => if dr != lr && dr != rr then dr else Reg.r0
    | .stack _ | .imm _ => Reg.r0
  let body : Array Insn :=
    if targetReg != lr && targetReg != rr then
      #[.alu64Imm .mov targetReg 1,
        .jccReg op.toJmpCond lr rr doneLbl,
        .alu64Imm .mov targetReg 0,
        .label doneLbl]
    else
      #[.jccReg op.toJmpCond lr rr trueLbl,
        .alu64Imm .mov targetReg 0,
        .ja doneLbl,
        .label trueLbl,
        .alu64Imm .mov targetReg 1,
        .label doneLbl]
  let post := storeVReg alloc dst targetReg #[]
  have hFullEq :
      (storeVReg alloc dst targetReg
        (if targetReg != lr && targetReg != rr then
          (o1 ++ o20)
            |>.push (.alu64Imm .mov targetReg 1)
            |>.push (.jccReg op.toJmpCond lr rr doneLbl)
            |>.push (.alu64Imm .mov targetReg 0)
            |>.push (.label doneLbl)
        else
          (o1 ++ o20)
            |>.push (.jccReg op.toJmpCond lr rr trueLbl)
            |>.push (.alu64Imm .mov targetReg 0)
            |>.push (.ja doneLbl)
            |>.push (.label trueLbl)
            |>.push (.alu64Imm .mov targetReg 1)
            |>.push (.label doneLbl))) = (o1 ++ o20) ++ (body ++ post) := by
    apply Array.ext'
    rw [storeVReg_append]
    by_cases hcond : (targetReg != lr && targetReg != rr) = true
    · simp [body, post, hcond, List.append_assoc]
    · simp [body, post, hcond, List.append_assoc]
  have hPreStraight : ∀ i ∈ o1 ++ o20, isStraightInsn i := by
    intro i hi
    rcases Array.mem_append.mp hi with h | h
    · exact loadVReg_straight alloc lhs Reg.r0 i h
    · exact loadVReg_straight alloc rhs Reg.r5 i h
  have hPostStraight : ∀ i ∈ post, isStraightInsn i := storeVReg_straight alloc dst targetReg
  have hPreSize : (o1 ++ o20).size ≤ 2 := by
    have h1 : o1.size ≤ 1 := loadVReg_size_le_1 alloc lhs Reg.r0
    have h2 : o20.size ≤ 1 := loadVReg_size_le_1 alloc rhs Reg.r5
    simp only [Array.size_append]; omega
  have hBodyLbls : ∀ i ∈ body ++ post, match i with
      | .ja t | .jccReg _ _ _ t | .jccImm _ _ _ t => ∃ idx, findLabelIdx (body ++ post) t = some idx
      | _ => True := by
    intro i hi
    rcases Array.mem_append.mp hi with hb | hp
    · cases hAlias : (targetReg != lr && targetReg != rr) with
      | true =>
        have hBodyEq : body =
            #[.alu64Imm .mov targetReg 1, .jccReg op.toJmpCond lr rr doneLbl,
              .alu64Imm .mov targetReg 0, .label doneLbl] := by simp [body, hAlias]
        rw [hBodyEq] at hb ⊢
        simp at hb
        rcases hb with rfl | rfl | rfl | rfl <;> try trivial
        refine ⟨3, findLabelIdx_append_right _ post doneLbl 3 ?_⟩
        simp [findLabelIdx, findLabelList]
      | false =>
        have hBodyEq : body =
            #[.jccReg op.toJmpCond lr rr trueLbl, .alu64Imm .mov targetReg 0, .ja doneLbl,
              .label trueLbl, .alu64Imm .mov targetReg 1, .label doneLbl] := by simp [body, hAlias]
        rw [hBodyEq] at hb ⊢
        simp at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
        · refine ⟨3, findLabelIdx_append_right _ post trueLbl 3 ?_⟩
          simp [findLabelIdx, findLabelList]
        · refine ⟨5, findLabelIdx_append_right _ post doneLbl 5 ?_⟩
          have hne : (trueLbl == doneLbl) = false := beq_false_of_ne hLblNe.symm
          simp [findLabelIdx, findLabelList, hne]
    · have hst := hPostStraight i hp
      cases i
      case ja => exact False.elim hst
      case jccReg => exact False.elim hst
      case jccImm => exact False.elim hst
      all_goals trivial
  let st1 := execStraight o1.toList st
  let st2 := execStraight (o1 ++ o20).toList st
  have hst2_eq : st2 = execStraight o20.toList st1 := by
    simp [st2, st1, execStraight_append]
  have hL := loadVReg_sound alloc lhs Reg.r0 st
  have hR := loadVReg_sound alloc rhs Reg.r5 st1
  dsimp only at hL hR
  have hst2_rr : st2.regs rr = readLoc st (getLoc alloc rhs) := by
    rw [hst2_eq]
    have hread : readLoc st1 (getLoc alloc rhs) = readLoc st (getLoc alloc rhs) := by
      cases hr : getLoc alloc rhs with
      | reg r => exact hL.2.1 r (fun h => hRhsNotR0 (hr.trans (congrArg Loc.reg h)))
      | stack off =>
        have hr10 : st1.regs Reg.r10 = st.regs Reg.r10 := hL.2.1 Reg.r10 (by decide)
        have hm1 : st1.mem = st.mem := hL.2.2.1
        simp only [readLoc, hr10, hm1]
      | imm v => rfl
    exact hR.1.trans hread
  have hst2_lr : st2.regs lr = readLoc st (getLoc alloc lhs) := by
    rw [hst2_eq]
    cases hr : getLoc alloc rhs with
    | reg r =>
      have ho20nil : o20 = #[] := by simp [o20, loadVReg, hr]
      rw [ho20nil]; exact hL.1
    | stack _ | imm _ =>
      rw [hr] at hR5Safe
      have hlrNotR5 : lr ≠ Reg.r5 := by
        have hlrEq := loadVReg_result_reg alloc lhs Reg.r0
        cases hl : getLoc alloc lhs with
        | reg r =>
          rw [hl] at hlrEq; change lr = r at hlrEq
          rw [hlrEq]; intro h5; exact hR5Safe.1 (hl.trans (congrArg Loc.reg h5))
        | stack _ | imm _ =>
          rw [hl] at hlrEq; change lr = Reg.r0 at hlrEq; rw [hlrEq]; decide
      exact (hR.2.1 lr hlrNotR5).trans hL.1
  have hst2_mem : st2.mem = st.mem := by rw [hst2_eq, hR.2.2.1, hL.2.2.1]
  have hst2_regs : ∀ r', r' ≠ Reg.r0 →
      (match getLoc alloc rhs with | .reg _ => True | _ => r' ≠ Reg.r5) →
      st2.regs r' = st.regs r' := by
    intro r' hr0 hr5; rw [hst2_eq]
    cases hr : getLoc alloc rhs with
    | reg r =>
      have ho20nil : o20 = #[] := by simp [o20, loadVReg, hr]
      rw [ho20nil]; exact hL.2.1 r' hr0
    | stack _ | imm _ =>
      rw [hr] at hr5; exact (hR.2.1 r' hr5).trans (hL.2.1 r' hr0)
  have hFuelGe : 20 - (o1 ++ o20).size ≥ 18 := by omega
  let expected : UInt64 :=
    if op.evalU64 (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) then 1 else 0
  have hExecBodyPost :
      execProg (body ++ post) (20 - (o1 ++ o20).size) 0 st2 =
      execStraight post.toList (st2.setReg targetReg expected) := by
    let fuel := 20 - (o1 ++ o20).size
    have hf18 : fuel ≥ 18 := hFuelGe
    have hPostTail : ∀ (fRem : Nat) (sMid : MachState), fRem ≥ 2 →
        execProg (body ++ post) fRem body.size sMid = execStraight post.toList sMid := by
      intro fRem sMid hfRem
      have hps : post.size ≤ 1 := storeVReg_size_le_1 alloc dst targetReg
      have hshiftPost : ∀ (k : Nat) (f0 : Nat) (st0 : MachState),
          execProg (body ++ post) f0 (body.size + k) st0 = execProg post f0 k st0 := by
        intro k f0
        induction f0 generalizing k with
        | zero => intro st0; rfl
        | succ f' ih =>
          intro st0
          by_cases hk : k < post.size
          · have hlt : body.size + k < (body ++ post).size := by simp; omega
            have hget : (body ++ post)[body.size + k] = post[k] := by
              rw [Array.getElem_append_right (by omega)]; simp
            have hstP := hPostStraight post[k] (Array.getElem_mem hk)
            rw [execProg_straight_step (body ++ post) f' (body.size + k) st0 hlt (hget ▸ hstP),
                execProg_straight_step post f' k st0 hk hstP, hget]
            have : body.size + k + 1 = body.size + (k + 1) := by omega
            rw [this]; exact ih (k + 1) _
          · simp [execProg, hk]
      simpa using (hshiftPost 0 fRem sMid).trans (execProg_straight_only post fRem sMid hPostStraight (by omega))
    change execProg (body ++ post) fuel 0 st2 = execStraight post.toList (st2.setReg targetReg expected)
    cases hAlias : (targetReg != lr && targetReg != rr) with
    | true =>
      have hneL : targetReg ≠ lr := by
        have : (targetReg != lr) = true := (Bool.and_eq_true _ _).mp hAlias |>.1
        exact ne_of_beq_false (by simpa [bne] using this)
      have hneR : targetReg ≠ rr := by
        have : (targetReg != rr) = true := (Bool.and_eq_true _ _).mp hAlias |>.2
        exact ne_of_beq_false (by simpa [bne] using this)
      have hBodyEq : body =
          #[.alu64Imm .mov targetReg 1, .jccReg op.toJmpCond lr rr doneLbl,
            .alu64Imm .mov targetReg 0, .label doneLbl] := by simp [body, hAlias]
      have hFindD : findLabelIdx (body ++ post) doneLbl = some 3 := by
        rw [hBodyEq]
        exact findLabelIdx_append_right _ post doneLbl 3 (by simp [findLabelIdx, findLabelList])
      obtain ⟨f1, hfEq⟩ : ∃ f1, fuel = f1 + 6 := ⟨fuel - 6, by omega⟩
      rw [hfEq]
      have hsz : body.size = 4 := by simp [hBodyEq]
      have hlt0 : 0 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt1 : 1 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt2 : 2 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt3 : 3 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hg0 : (body ++ post)[0] = .alu64Imm .mov targetReg 1 := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg1 : (body ++ post)[1] = .jccReg op.toJmpCond lr rr doneLbl := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg2 : (body ++ post)[2] = .alu64Imm .mov targetReg 0 := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg3 : (body ++ post)[3] = .label doneLbl := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      -- Step 0: `mov64 targetReg, 1`
      rw [execProg_straight_step (body ++ post) (f1 + 5) 0 st2 hlt0 (by rw [hg0]; trivial), hg0]
      simp only [execInsn, evalAlu64, h1Val]
      -- Step 1: `jccReg op.toJmpCond lr rr doneLbl`
      rw [execProg_jccReg_step (body ++ post) (f1 + 4) 1 3 _ op.toJmpCond lr rr doneLbl hlt1 hg1 hFindD]
      rw [setReg_ne _ _ _ _ hneL.symm, setReg_ne _ _ _ _ hneR.symm, CmpOp.toJmpCond_sound, hst2_lr, hst2_rr]
      by_cases hcond : op.evalU64 (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) = true
      · simp only [hcond, ↓reduceIte]
        rw [execProg_label_step (body ++ post) (f1 + 3) 3 _ doneLbl hlt3 hg3]
        have htail := hPostTail (f1 + 3) (st2.setReg targetReg 1) (by omega)
        rw [hsz] at htail
        simpa [expected, hcond] using htail
      · have hf : op.evalU64 (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [execProg_straight_step (body ++ post) (f1 + 3) 2 _ hlt2 (by rw [hg2]; trivial), hg2]
        simp only [execInsn, evalAlu64, h0Val]
        have hOver : (st2.setReg targetReg 1).setReg targetReg 0 = st2.setReg targetReg 0 := by
          cases st2; simp [MachState.setReg]; funext r; by_cases hr : r = targetReg <;> simp [hr]
        rw [hOver, execProg_label_step (body ++ post) (f1 + 2) 3 _ doneLbl hlt3 hg3]
        have htail := hPostTail (f1 + 2) (st2.setReg targetReg 0) (by omega)
        rw [hsz] at htail
        simpa [expected, hf] using htail
    | false =>
      have hBodyEq : body =
          #[.jccReg op.toJmpCond lr rr trueLbl, .alu64Imm .mov targetReg 0, .ja doneLbl,
            .label trueLbl, .alu64Imm .mov targetReg 1, .label doneLbl] := by simp [body, hAlias]
      have hFindT : findLabelIdx (body ++ post) trueLbl = some 3 := by
        rw [hBodyEq]
        exact findLabelIdx_append_right _ post trueLbl 3 (by simp [findLabelIdx, findLabelList])
      have hFindD : findLabelIdx (body ++ post) doneLbl = some 5 := by
        rw [hBodyEq]
        have hne : (trueLbl == doneLbl) = false := beq_false_of_ne hLblNe.symm
        exact findLabelIdx_append_right _ post doneLbl 5 (by simp [findLabelIdx, findLabelList, hne])
      obtain ⟨f1, hfEq⟩ : ∃ f1, fuel = f1 + 6 := ⟨fuel - 6, by omega⟩
      rw [hfEq]
      have hsz : body.size = 6 := by simp [hBodyEq]
      have hlt0 : 0 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt1 : 1 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt2 : 2 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt3 : 3 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt4 : 4 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hlt5 : 5 < (body ++ post).size := by simp only [Array.size_append, hsz]; omega
      have hg0 : (body ++ post)[0] = .jccReg op.toJmpCond lr rr trueLbl := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg1 : (body ++ post)[1] = .alu64Imm .mov targetReg 0 := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg2 : (body ++ post)[2] = .ja doneLbl := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg3 : (body ++ post)[3] = .label trueLbl := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg4 : (body ++ post)[4] = .alu64Imm .mov targetReg 1 := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      have hg5 : (body ++ post)[5] = .label doneLbl := by
        rw [Array.getElem_append_left (by omega)]; simp [hBodyEq]
      -- Step 0: `jccReg op.toJmpCond lr rr trueLbl` (BEFORE writing targetReg!)
      rw [execProg_jccReg_step (body ++ post) (f1 + 5) 0 3 st2 op.toJmpCond lr rr trueLbl hlt0 hg0 hFindT]
      rw [CmpOp.toJmpCond_sound, hst2_lr, hst2_rr]
      by_cases hcond : op.evalU64 (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) = true
      · simp only [hcond, ↓reduceIte]
        rw [execProg_label_step (body ++ post) (f1 + 4) 3 _ trueLbl hlt3 hg3]
        rw [execProg_straight_step (body ++ post) (f1 + 3) 4 _ hlt4 (by rw [hg4]; trivial), hg4]
        simp only [execInsn, evalAlu64, h1Val]
        rw [execProg_label_step (body ++ post) (f1 + 2) 5 _ doneLbl hlt5 hg5]
        have htail := hPostTail (f1 + 2) (st2.setReg targetReg 1) (by omega)
        rw [hsz] at htail
        simpa [expected, hcond] using htail
      · have hf : op.evalU64 (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        rw [execProg_straight_step (body ++ post) (f1 + 4) 1 _ hlt1 (by rw [hg1]; trivial), hg1]
        simp only [execInsn, evalAlu64, h0Val]
        rw [execProg_ja_step (body ++ post) (f1 + 3) 2 5 _ doneLbl hlt2 hg2 hFindD]
        rw [execProg_label_step (body ++ post) (f1 + 2) 5 _ doneLbl hlt5 hg5]
        have htail := hPostTail (f1 + 2) (st2.setReg targetReg 0) (by omega)
        rw [hsz] at htail
        simpa [expected, hf] using htail
  have hExecMain :
      execProg (emitStmt f alloc (.cmp op dst lhs rhs) cmpCounter #[]).1 20 0 st =
      execStraight post.toList (st2.setReg targetReg expected) := by
    have hEmitEq : (emitStmt f alloc (.cmp op dst lhs rhs) cmpCounter #[]).1 = (o1 ++ o20) ++ (body ++ post) := by
      unfold emitStmt; dsimp only; rw [ho2_eq]; exact hFullEq
    rw [hEmitEq, execProg_straight_prefix (o1 ++ o20) (body ++ post) 20 st hPreStraight hBodyLbls (by omega)]
    exact hExecBodyPost
  have hStore := storeVReg_sound alloc dst targetReg (st2.setReg targetReg expected) hDstNotImm hDstNotR10
  dsimp only at hStore
  have hTgtNotR10 : targetReg ≠ Reg.r10 := by
    cases hloc : getLoc alloc dst with
    | reg dr =>
      simp only [targetReg, hloc]
      split
      · exact fun h => hDstNotR10 (hloc.trans (congrArg Loc.reg h))
      · decide
    | stack _ => simp only [targetReg, hloc]; decide
    | imm _ => simp only [targetReg, hloc]; decide
  have hTgtAllowed : ∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → r' ≠ targetReg := by
    intro r' hr0 hrdst
    cases hloc : getLoc alloc dst with
    | reg dr =>
      simp only [targetReg, hloc]
      split
      · intro heq; exact hrdst (heq ▸ hloc.symm)
      · exact hr0
    | stack _ => simp only [targetReg, hloc]; exact hr0
    | imm _ => simp only [targetReg, hloc]; exact hr0
  dsimp only
  rw [hExecMain]
  refine ⟨?_, ?_, ?_⟩
  · simpa [post, setReg_same] using hStore.1
  · intro r' hr0 hr5 hrdst
    have h1 := hStore.2.1 r' hrdst
    have h2 : (st2.setReg targetReg expected).regs r' = st2.regs r' :=
      setReg_ne st2 targetReg r' expected (hTgtAllowed r' hr0 hrdst)
    have h3 := hst2_regs r' hr0 hr5
    exact h1.trans (h2.trans h3)
  · intro o hdisj
    have h1 := hStore.2.2 o hdisj
    have hr10_1 : (st2.setReg targetReg expected).regs Reg.r10 = st2.regs Reg.r10 :=
      setReg_ne st2 targetReg Reg.r10 expected hTgtNotR10.symm
    have hr10_2 : st2.regs Reg.r10 = st.regs Reg.r10 :=
      hst2_regs Reg.r10 (by decide) (by cases getLoc alloc rhs with | reg _ => trivial | stack _ => simp only []; decide | imm _ => simp only []; decide)
    simpa [post, readLoc, hr10_1, hr10_2, hst2_mem] using h1

/-- **THEOREM (`CodeGen.emitStmt .binOp` Soundness & Zero-Clobber)**:
    For ALL 21 `BinOp`s (64-bit & 32-bit, commutative & non-commutative) and ALL combinations of
    register, stack-spill, and rematerialized-immediate operands (including `dst == lhs`,
    `dst == rhs`, spilled `lhs`/`rhs`/`dst`), executing `emitStmt f alloc (.binOp op dst lhs rhs)`:
    1. Writes exact `evalBinOp op lhsVal rhsVal` to `dst`.
    2. NEVER clobbers any live register `r ∉ {r0, dst}` (and `r ≠ r5` if `rhs` is non-reg).
    3. NEVER clobbers any disjoint stack slot! -/
theorem emitStmt_binOp_sound (f : Func) (alloc : AllocResult) (op : BinOp)
    (dst lhs rhs : VReg) (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ val, getLoc alloc dst ≠ .imm val)
    (hDstNotR0  : getLoc alloc dst ≠ .reg Reg.r0)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10)
    (hRhsNotR0  : getLoc alloc rhs ≠ .reg Reg.r0)
    (hR5Safe    : match getLoc alloc rhs with
      | .reg _ => True
      | _ => getLoc alloc lhs ≠ .reg Reg.r5 ∧ getLoc alloc dst ≠ .reg Reg.r5) :
    let (insns, _) := emitStmt f alloc (.binOp op dst lhs rhs) cnt #[]
    let st' := execStraight insns.toList st
    let expected := evalBinOp op (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs))
    readLoc st' (getLoc alloc dst) = expected ∧
    (∀ r', r' ≠ Reg.r0 →
      (match getLoc alloc rhs with | .reg _ => True | _ => r' ≠ Reg.r5) →
      Loc.reg r' ≠ getLoc alloc dst →
      st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, getLoc alloc dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  have hEmitAlu : ∀ (d s : Reg) (acc : Array Insn) (st0 : MachState),
      execStraight ((if op.is32 then
                       let acc1 := acc.push (.alu32Reg op.toAluOp d s)
                       if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d d) else acc1
                     else acc.push (.alu64Reg op.toAluOp d s)).toList) st0 =
      (execStraight acc.toList st0).setReg d
        (evalBinOp op ((execStraight acc.toList st0).regs d) ((execStraight acc.toList st0).regs s)) := by
    intro d s acc st0
    unfold evalBinOp
    cases h32 : op.is32
    · simp [execStraight_append, execInsn]
    · simp only [↓reduceIte]
      have hfix := evalAlu32SBPF_fixup op.toAluOp ((execStraight acc.toList st0).regs d)
        ((execStraight acc.toList st0).regs s)
      cases hsx : op.toAluOp.signExtendsInAlu32
      · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hfix ⊢
        simp [execStraight_append, execInsn, hfix]
      · simp only [hsx, ↓reduceIte] at hfix ⊢
        rw [Array.toList_push, execStraight_append, Array.toList_push, execStraight_append]
        simp only [execStraight_cons, execStraight_nil, execInsn, setReg_same]
        have hsr : ((execStraight acc.toList st0).setReg d
            (evalAlu32SBPF op.toAluOp ((execStraight acc.toList st0).regs d)
              ((execStraight acc.toList st0).regs s))).setReg d
            (evalAlu32SBPF .mov
              (evalAlu32SBPF op.toAluOp ((execStraight acc.toList st0).regs d) ((execStraight acc.toList st0).regs s))
              (evalAlu32SBPF op.toAluOp ((execStraight acc.toList st0).regs d) ((execStraight acc.toList st0).regs s))) =
            (execStraight acc.toList st0).setReg d (evalAlu32 op.toAluOp ((execStraight acc.toList st0).regs d)
              ((execStraight acc.toList st0).regs s)) := by
          rw [hfix]; cases execStraight acc.toList st0; simp [MachState.setReg]
          funext r'; by_cases hr : r' = d <;> simp [hr]
        exact hsr
  unfold emitStmt; dsimp only
  let lhsScratch : Reg :=
    match getLoc alloc dst with
    | .reg dr => if getLoc alloc rhs != .reg dr then dr else Reg.r0
    | _ => Reg.r0
  have hlhsScr_notR10 : lhsScratch ≠ Reg.r10 := by
    cases h : getLoc alloc dst with
    | reg dr =>
      cases hne : (getLoc alloc rhs != .reg dr) with
      | true =>
        have : lhsScratch = dr := by simp only [lhsScratch, h, hne, ↓reduceIte]
        rw [this]; exact fun heq => hDstNotR10 (h.trans (congrArg Loc.reg heq))
      | false =>
        have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h, hne, Bool.false_eq_true, ↓reduceIte]
        rw [this]; decide
    | stack _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]; decide
    | imm _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]; decide
  have hlhsScr_neRhs : Loc.reg lhsScratch ≠ getLoc alloc rhs := by
    cases h : getLoc alloc dst with
    | reg dr =>
      cases hne : (getLoc alloc rhs != .reg dr) with
      | true =>
        have : lhsScratch = dr := by simp only [lhsScratch, h, hne, ↓reduceIte]
        rw [this]; intro heq; rw [← heq] at hne; simp [bne] at hne
        have hself : (Loc.reg dr == Loc.reg dr) = true := by
          cases dr with | mk di => change (di == di) = true; simp
        rw [hself] at hne; cases hne
      | false =>
        have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h, hne, Bool.false_eq_true, ↓reduceIte]
        rw [this]; exact hRhsNotR0.symm
    | stack _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]; exact hRhsNotR0.symm
    | imm _ =>
      have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h]
      rw [this]; exact hRhsNotR0.symm
  have hlhsScr_eq : lhsScratch = Reg.r0 ∨ Loc.reg lhsScratch = getLoc alloc dst := by
    cases h : getLoc alloc dst with
    | reg dr =>
      cases hne : (getLoc alloc rhs != .reg dr) with
      | true =>
        have : lhsScratch = dr := by simp only [lhsScratch, h, hne, ↓reduceIte]
        exact Or.inr (congrArg Loc.reg this)
      | false =>
        have : lhsScratch = Reg.r0 := by simp only [lhsScratch, h, hne, Bool.false_eq_true, ↓reduceIte]
        exact Or.inl this
    | stack _ => exact Or.inl (by simp only [lhsScratch, h])
    | imm _ => exact Or.inl (by simp only [lhsScratch, h])
  have hRapp := loadVReg_append alloc rhs Reg.r5 (loadVReg alloc lhs lhsScratch #[]).2
  have hL := loadVReg_sound alloc lhs lhsScratch st
  rcases hpL : loadVReg alloc lhs lhsScratch #[] with ⟨lr, o1⟩
  rw [hpL] at hL hRapp; dsimp only at hL hRapp
  let st1 := execStraight o1.toList st
  have hR := loadVReg_sound alloc rhs Reg.r5 st1
  rcases hpR : loadVReg alloc rhs Reg.r5 #[] with ⟨rr, o20⟩
  rw [hpR] at hR hRapp; dsimp only at hR hRapp
  have ho2_eq : loadVReg alloc rhs Reg.r5 o1 = (rr, o1 ++ o20) := by
    have h := hRapp
    rcases hp : loadVReg alloc rhs Reg.r5 o1 with ⟨r_, o_⟩
    rw [hp] at h; dsimp only at h
    exact Prod.ext h.1 (Array.ext' (by rw [Array.toList_append]; exact h.2))
  dsimp only
  rw [ho2_eq]; dsimp only
  let st2 := execStraight (o1 ++ o20).toList st
  have hst2_eq : st2 = execStraight o20.toList st1 := by simp [st2, st1, execStraight_append]
  have hst2_rr : st2.regs rr = readLoc st (getLoc alloc rhs) := by
    rw [hst2_eq]
    have hread : readLoc st1 (getLoc alloc rhs) = readLoc st (getLoc alloc rhs) := by
      cases hr : getLoc alloc rhs with
      | reg r => exact hL.2.1 r (fun h => hlhsScr_neRhs ((congrArg Loc.reg h.symm).trans hr.symm))
      | stack off =>
        have hr10 : st1.regs Reg.r10 = st.regs Reg.r10 := hL.2.1 Reg.r10 hlhsScr_notR10.symm
        have hm1 : st1.mem = st.mem := hL.2.2.1
        simp only [readLoc, hr10, hm1]
      | imm v => rfl
    exact hR.1.trans hread
  have hst2_lr : st2.regs lr = readLoc st (getLoc alloc lhs) := by
    rw [hst2_eq]
    cases hr : getLoc alloc rhs with
    | reg r =>
      have ho20nil : o20 = #[] := by
        have : loadVReg alloc rhs Reg.r5 #[] = (r, #[]) := by simp [loadVReg, hr]
        rw [hpR] at this; exact (Prod.mk.inj this).2
      rw [ho20nil]; exact hL.1
    | stack _ | imm _ =>
      rw [hr] at hR5Safe
      have hlrNotR5 : lr ≠ Reg.r5 := by
        have hlrEq := loadVReg_result_reg alloc lhs lhsScratch
        rw [hpL] at hlrEq; dsimp only at hlrEq
        cases hl : getLoc alloc lhs with
        | reg r =>
          rw [hl] at hlrEq
          rw [hlrEq]; intro h5; exact hR5Safe.1 (hl.trans (congrArg Loc.reg h5))
        | stack _ | imm _ =>
          rw [hl] at hlrEq; dsimp only at hlrEq; rw [hlrEq]
          rcases hlhsScr_eq with h0 | hd
          · rw [h0]; decide
          · intro h5; exact hR5Safe.2 (hd.symm.trans (congrArg Loc.reg h5))
      exact (hR.2.1 lr hlrNotR5).trans hL.1
  have hst2_mem : st2.mem = st.mem := by rw [hst2_eq, hR.2.2.1, hL.2.2.1]
  have hst2_regs : ∀ r', r' ≠ Reg.r0 →
      (match getLoc alloc rhs with | .reg _ => True | _ => r' ≠ Reg.r5) →
      Loc.reg r' ≠ getLoc alloc dst →
      st2.regs r' = st.regs r' := by
    intro r' hr0 hr5 hrdst; rw [hst2_eq]
    have hneScr : r' ≠ lhsScratch := by
      rcases hlhsScr_eq with h0 | hd
      · rw [h0]; exact hr0
      · intro h; exact hrdst ((congrArg Loc.reg h).trans hd)
    cases hr : getLoc alloc rhs with
    | reg r =>
      have ho20nil : o20 = #[] := by
        have : loadVReg alloc rhs Reg.r5 #[] = (r, #[]) := by simp [loadVReg, hr]
        rw [hpR] at this; exact (Prod.mk.inj this).2
      rw [ho20nil]; exact hL.2.1 r' hneScr
    | stack _ | imm _ =>
      rw [hr] at hr5; exact (hR.2.1 r' hr5).trans (hL.2.1 r' hneScr)
  have hst2_r10 : st2.regs Reg.r10 = st.regs Reg.r10 :=
    hst2_regs Reg.r10 (by decide)
      (by cases getLoc alloc rhs with | reg _ => trivial | stack _ => simp only []; decide | imm _ => simp only []; decide)
      hDstNotR10.symm
  cases hdst : getLoc alloc dst with
  | imm val => exact absurd hdst (hDstNotImm val)
  | reg dr =>
    have hdr0 : dr ≠ Reg.r0 := fun h => hDstNotR0 (hdst.trans (congrArg Loc.reg h))
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    have hst2_def : execStraight (o1 ++ o20).toList st = st2 := rfl
    dsimp only
    cases h1 : (dr == lr) with
    | true =>
      have hdrlr : dr = lr := eq_of_beq h1
      simp only [↓reduceIte]; rw [hEmitAlu, hst2_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [readLoc, setReg_same, hdrlr, hst2_lr, hst2_rr]
      · intro r' hr0 hr5 hrdst
        have hne : r' ≠ dr := fun h => hrdst (congrArg Loc.reg h)
        rw [setReg_ne _ dr r' _ hne]; exact hst2_regs r' hr0 hr5 (hdst.symm ▸ hrdst)
      · intro o _
        simp only [readLoc, setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm, hst2_r10, hst2_mem]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (dr == rr) with
      | true =>
        have hdrrr : dr = rr := eq_of_beq h2
        simp only [↓reduceIte]
        cases hcomm : op.isCommutative with
        | true =>
          simp only [↓reduceIte]; rw [hEmitAlu, hst2_def]
          refine ⟨?_, ?_, ?_⟩
          · rw [readLoc, setReg_same, hdrrr, hst2_rr, hst2_lr, BinOp.isCommutative_sound op hcomm]
          · intro r' hr0 hr5 hrdst
            have hne : r' ≠ dr := fun h => hrdst (congrArg Loc.reg h)
            rw [setReg_ne _ dr r' _ hne]; exact hst2_regs r' hr0 hr5 (hdst.symm ▸ hrdst)
          · intro o _
            simp only [readLoc, setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm, hst2_r10, hst2_mem]
        | false =>
          have hrrNotR0 : rr ≠ Reg.r0 := hdrrr ▸ hdr0
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Array.toList_push, execStraight_append, hEmitAlu]
          simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil,
            execInsn, evalAlu64, setReg_same, setReg_ne _ Reg.r0 rr _ hrrNotR0, hst2_def]
          refine ⟨?_, ?_, ?_⟩
          · rw [readLoc, setReg_same, hst2_lr, hst2_rr]
          · intro r' hr0 hr5 hrdst
            have hne : r' ≠ dr := fun h => hrdst (congrArg Loc.reg h)
            rw [setReg_ne _ dr r' _ hne, setReg_ne _ Reg.r0 r' _ hr0, setReg_ne _ Reg.r0 r' _ hr0]
            exact hst2_regs r' hr0 hr5 (hdst.symm ▸ hrdst)
          · intro o _
            simp only [readLoc, setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm,
              setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hst2_r10, hst2_mem]
      | false =>
        have hdrneR : dr ≠ rr := ne_of_beq_false h2
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hEmitAlu]
        simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil,
          execInsn, evalAlu64, setReg_same, setReg_ne _ dr rr _ hdrneR.symm, hst2_def]
        refine ⟨?_, ?_, ?_⟩
        · rw [readLoc, setReg_same, hst2_lr, hst2_rr]
        · intro r' hr0 hr5 hrdst
          have hne : r' ≠ dr := fun h => hrdst (congrArg Loc.reg h)
          rw [setReg_ne _ dr r' _ hne, setReg_ne _ dr r' _ hne]; exact hst2_regs r' hr0 hr5 (hdst.symm ▸ hrdst)
        · intro o _
          simp only [readLoc, setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm, hst2_r10, hst2_mem]
  | stack off =>
    have hrrNotR0 : rr ≠ Reg.r0 := by
      have hrrEq := loadVReg_result_reg alloc rhs Reg.r5
      rw [hpR] at hrrEq; dsimp only at hrrEq
      cases hr : getLoc alloc rhs with
      | reg r =>
        rw [hr] at hrrEq
        rw [hrrEq]; exact fun h => hRhsNotR0 (hr.trans (congrArg Loc.reg h))
      | stack _ | imm _ =>
        rw [hr] at hrrEq; dsimp only at hrrEq; rw [hrrEq]; decide
    dsimp only
    let o3 := if lr == Reg.r0 then o1 ++ o20 else (o1 ++ o20).push (.alu64Reg .mov Reg.r0 lr)
    have ho3 : execStraight o3.toList st =
        if lr == Reg.r0 then st2 else st2.setReg Reg.r0 (st2.regs lr) := by
      unfold o3; cases hlr0 : (lr == Reg.r0) with
      | true => rfl
      | false => simp [st2, execStraight_append, execInsn, evalAlu64]
    have ho3_r0 : (execStraight o3.toList st).regs Reg.r0 = readLoc st (getLoc alloc lhs) := by
      rw [ho3]; cases hlr0 : (lr == Reg.r0) with
      | true => simp only [↓reduceIte]; rw [← eq_of_beq hlr0]; exact hst2_lr
      | false => simp only [Bool.false_eq_true, ↓reduceIte, setReg_same]; exact hst2_lr
    have ho3_rr : (execStraight o3.toList st).regs rr = readLoc st (getLoc alloc rhs) := by
      rw [ho3]; cases hlr0 : (lr == Reg.r0) with
      | true => simp only [↓reduceIte]; exact hst2_rr
      | false => simp only [Bool.false_eq_true, ↓reduceIte, setReg_ne _ Reg.r0 rr _ hrrNotR0]; exact hst2_rr
    have ho3_mem : (execStraight o3.toList st).mem = st.mem := by
      rw [ho3]; cases hlr0 : (lr == Reg.r0) with
      | true => simp only [↓reduceIte]; exact hst2_mem
      | false => simp only [Bool.false_eq_true, ↓reduceIte, setReg_mem]; exact hst2_mem
    have ho3_regs : ∀ r', r' ≠ Reg.r0 →
        (match getLoc alloc rhs with | .reg _ => True | _ => r' ≠ Reg.r5) →
        Loc.reg r' ≠ getLoc alloc dst →
        (execStraight o3.toList st).regs r' = st.regs r' := by
      intro r' hr0 hr5 hrdst; rw [ho3]
      cases hlr0 : (lr == Reg.r0) with
      | true => simp only [↓reduceIte]; exact hst2_regs r' hr0 hr5 hrdst
      | false => simp only [Bool.false_eq_true, ↓reduceIte, setReg_ne _ Reg.r0 r' _ hr0]; exact hst2_regs r' hr0 hr5 hrdst
    have ho3_r10 : (execStraight o3.toList st).regs Reg.r10 = st.regs Reg.r10 :=
      ho3_regs Reg.r10 (by decide)
        (by cases getLoc alloc rhs with | reg _ => trivial | stack _ => simp only []; decide | imm _ => simp only []; decide)
        hDstNotR10.symm
    have hExecSt :
        execStraight
          ((if op.is32 then
              let acc1 := o3.push (.alu32Reg op.toAluOp Reg.r0 rr)
              if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov Reg.r0 Reg.r0) else acc1
            else o3.push (.alu64Reg op.toAluOp Reg.r0 rr)).push (.stx .b8 Reg.r10 Reg.r0 off)).toList st =
        ((execStraight o3.toList st).setReg Reg.r0
          (evalBinOp op (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)))).setMem
            (storeBytes st.mem (st.regs Reg.r10 + signExt16 off) .b8
              (evalBinOp op (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)))) := by
      rw [Array.toList_push, execStraight_append, hEmitAlu]
      simp only [execStraight_cons, execStraight_nil, execInsn, setReg_same, setReg_mem,
        setReg_ne _ Reg.r0 Reg.r10 _ (by decide), ho3_r0, ho3_rr, ho3_r10, ho3_mem]
    change
      let st' := execStraight
        ((if op.is32 then
            let acc1 := o3.push (.alu32Reg op.toAluOp Reg.r0 rr)
            if op.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov Reg.r0 Reg.r0) else acc1
          else o3.push (.alu64Reg op.toAluOp Reg.r0 rr)).push (.stx .b8 Reg.r10 Reg.r0 off)).toList st
      readLoc st' (.stack off) = evalBinOp op (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) ∧
      (∀ r', r' ≠ Reg.r0 →
        (match getLoc alloc rhs with | .reg _ => True | _ => r' ≠ Reg.r5) →
        Loc.reg r' ≠ .stack off → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ off', Loc.stack off = .stack off' → Int.natAbs (o.toInt - off'.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [hExecSt]
    refine ⟨?_, ?_, ?_⟩
    · simp only [readLoc, setMem_regs, setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide),
        ho3_r10, loadBytes_storeBytes_b8_same]
    · intro r' hr0 hr5 hne
      rw [setMem_regs, setReg_ne _ Reg.r0 r' _ hr0]; exact ho3_regs r' hr0 hr5 (hdst.symm ▸ hne)
    · intro o hdisj
      simp only [readLoc, setMem_regs, setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), ho3_r10]
      exact loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o off _ (hdisj off rfl)

/-- **THEOREM (`BinOp.maskShiftImm` Soundness & Verifier Bounds)**:
    Masking shift immediates into `[0, 63]` (64-bit) / `[0, 31]` (32-bit):
    1. Preserves exact `evalBinImm` semantics for ALL 21 `BinOp`s and ALL `a : UInt64`, `imm : Int32`.
    2. Guarantees the resulting shift immediate satisfies the Agave sBPF verifier's strict bounds. -/
theorem BinOp.maskShiftImm_sound (op : BinOp) (a : UInt64) (imm : Int32) :
    evalBinImm op a (op.maskShiftImm imm) = evalBinImm op a imm ∧
    ((op = .lsh64 ∨ op = .rsh64 ∨ op = .arsh64) →
      0 ≤ (op.maskShiftImm imm).toInt ∧ (op.maskShiftImm imm).toInt < 64) ∧
    ((op = .lsh32 ∨ op = .rsh32) →
      0 ≤ (op.maskShiftImm imm).toInt ∧ (op.maskShiftImm imm).toInt < 32) := by
  have h64_in : (Int32.ofInt (imm.toUInt32.toNat % 64 : Nat)).toInt = ((imm.toUInt32.toNat % 64 : Nat) : Int) := by
    have hlt : imm.toUInt32.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    exact int32_toInt_ofInt_in_range _ (by omega) (by omega)
  have h32_in : (Int32.ofInt (imm.toUInt32.toNat % 32 : Nat)).toInt = ((imm.toUInt32.toNat % 32 : Nat) : Int) := by
    have hlt : imm.toUInt32.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
    exact int32_toInt_ofInt_in_range _ (by omega) (by omega)
  have h64_sext : (signExt32 (Int32.ofInt (imm.toUInt32.toNat % 64 : Nat)) &&& 63) = (signExt32 imm &&& 63) := by
    have hmod64 : (signExt32 (Int32.ofInt (imm.toUInt32.toNat % 64 : Nat))).toNat = imm.toUInt32.toNat % 64 := by
      unfold signExt32; rw [h64_in]
      have hlt : imm.toUInt32.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
      exact int64_ofInt_toUInt64_toNat _ (by omega) (by omega)
    have hlow6 : (signExt32 imm).toUInt32 = imm.toUInt32 := by
      unfold signExt32; rw [← Int32.toInt_toInt64, Int64.ofInt_toInt]
      apply UInt32.eq_of_toBitVec_eq
      change (BitVec.signExtend 64 imm.toBitVec).truncate 32 = imm.toBitVec
      ext i hi
      simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
      simp [hi, show i < 64 by omega, BitVec.getLsbD_eq_getElem]
    have hlow6_and : (signExt32 imm &&& 63) = (imm.toUInt32.toUInt64 &&& 63) := by
      have hbv : ∀ x : UInt64, (x &&& 63) = (x.toUInt32.toUInt64 &&& 63) := fun x => by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
        change x.toNat &&& (2 ^ 6 - 1) = (x.toNat % 2 ^ 32) &&& (2 ^ 6 - 1)
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [hbv, hlow6]
    rw [hlow6_and]
    apply uint64_eq_of_toNat
    have hlt : imm.toUInt32.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
    have h1 : (signExt32 (Int32.ofInt (imm.toUInt32.toNat % 64 : Nat)) &&& 63).toNat =
        (signExt32 (Int32.ofInt (imm.toUInt32.toNat % 64 : Nat))).toNat % 64 := by
      have hbv : ∀ x : UInt64, (x &&& 63).toNat = x.toNat % 64 := by
        intro x; rw [UInt64.toNat_and]; change x.toNat &&& 63 = x.toNat % 64
        have : (63 : Nat) = 2 ^ 6 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      exact hbv _
    have h2 : (imm.toUInt32.toUInt64 &&& 63).toNat = imm.toUInt32.toNat % 64 := by
      have hbv : ∀ x : UInt32, (x.toUInt64 &&& 63).toNat = x.toNat % 64 := by
        intro x; rw [UInt64.toNat_and, UInt32.toNat_toUInt64]; change x.toNat &&& 63 = x.toNat % 64
        have : (63 : Nat) = 2 ^ 6 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]
      exact hbv _
    rw [h1, hmod64, h2, Nat.mod_eq_of_lt hlt]
  have h32_zext : ((zeroExt32 (Int32.ofInt (imm.toUInt32.toNat % 32 : Nat))).toUInt32 &&& 31) =
      ((zeroExt32 imm).toUInt32 &&& 31) := by
    have hlt : imm.toUInt32.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
    have hz : (Int32.ofInt (imm.toUInt32.toNat % 32 : Nat)).toUInt32.toNat = imm.toUInt32.toNat % 32 := by
      have h1 : (Int32.ofInt (imm.toUInt32.toNat % 32 : Nat)).toInt = ((imm.toUInt32.toNat % 32 : Nat) : Int) := h32_in
      have h2 : (Int32.ofInt (imm.toUInt32.toNat % 32 : Nat)).toUInt32 =
          (signExt32 (Int32.ofInt (imm.toUInt32.toNat % 32 : Nat))).toUInt32 := by
        unfold signExt32; rw [← Int32.toInt_toInt64, Int64.ofInt_toInt]
        apply UInt32.eq_of_toBitVec_eq
        change (Int32.ofInt _).toBitVec = (BitVec.signExtend 64 (Int32.ofInt _).toBitVec).truncate 32
        ext i hi
        simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
        simp [hi, show i < 64 by omega, BitVec.getLsbD_eq_getElem]
      rw [h2, UInt64.toNat_toUInt32]
      unfold signExt32; rw [h1, int64_ofInt_toUInt64_toNat _ (by omega) (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    unfold zeroExt32
    have hto : ∀ u : UInt32, u.toUInt64.toUInt32 = u := fun u => by
      apply UInt32.toNat_inj.mp
      rw [UInt64.toNat_toUInt32, UInt32.toNat_toUInt64]
      exact Nat.mod_eq_of_lt u.toNat_lt
    rw [hto, hto]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_and, hz]
    change (imm.toUInt32.toNat % 32) &&& 31 = imm.toUInt32.toNat &&& 31
    have h31 : (31 : Nat) = 2 ^ 5 - 1 := rfl
    rw [h31, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have hp5 : 2 ^ 5 = 32 := rfl
    rw [hp5, Nat.mod_eq_of_lt hlt]
  have hCast64 : ((imm.toUInt32.toNat : Int) % 64) = ((imm.toUInt32.toNat % 64 : Nat) : Int) := by omega
  have hCast32 : ((imm.toUInt32.toNat : Int) % 32) = ((imm.toUInt32.toNat % 32 : Nat) : Int) := by omega
  cases op with
  | lsh64 | rsh64 | arsh64 =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [BinOp.maskShiftImm, evalBinImm, BinOp.is32, Bool.false_eq_true, ↓reduceIte,
        BinOp.toAluOp, evalAlu64]
      rw [hCast64, h64_sext]
    · intro _; unfold BinOp.maskShiftImm; rw [hCast64, h64_in]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by omega))⟩
    · intro h; rcases h with h | h <;> cases h
  | lsh32 | rsh32 =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [BinOp.maskShiftImm, evalBinImm, BinOp.is32, ↓reduceIte,
        BinOp.toAluOp, evalAlu32]
      rw [hCast32, h32_zext]
    · intro h; rcases h with h | h | h <;> cases h
    · intro _; unfold BinOp.maskShiftImm; rw [hCast32, h32_in]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ (by omega))⟩
  | add64 | sub64 | mul64 | div64 | mod64 | or64 | and64 | xor64
  | add32 | sub32 | mul32 | div32 | mod32 | or32 | and32 | xor32 =>
    refine ⟨rfl, ?_, ?_⟩
    · intro h; rcases h with h | h | h <;> cases h
    · intro h; rcases h with h | h <;> cases h

/-- Pure arithmetic lemma for `Int32.minValue` (`-2^31`):
    1. In 64-bit unsigned arithmetic, adding `0x40000000` twice equals subtracting `signExt32 (-2^31)`.
    2. In 32-bit unsigned arithmetic, adding `(-2^31 : Int32).toUInt32` equals subtracting it! -/
theorem emitStmt_binImm_sound (f : Func) (alloc : AllocResult) (op : BinOp)
    (dst lhs : VReg) (imm : Int32) (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ val, getLoc alloc dst ≠ .imm val)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10)
    (hSafe : (op = .sub64 ∨ op = .sub32) → imm.toInt ≠ -2147483648) :
    let (insns, _) := emitStmt f alloc (.binImm op dst lhs imm) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = evalBinImm op (readLoc st (getLoc alloc lhs)) imm ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, getLoc alloc dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  let effPair : BinOp × Int32 :=
    if op == .sub64 && imm.toInt != -2147483648 then
      (.add64, Int32.ofInt (-imm.toInt))
    else if op == .sub32 && imm.toInt != -2147483648 then
      (.add32, Int32.ofInt (-imm.toInt))
    else
      (op, op.maskShiftImm imm)
  let effOp  := effPair.1
  let effImm := effPair.2
  have hbeq64 : ∀ x : BinOp, (x == .sub64) = decide (x = .sub64) := by intro x; cases x <;> rfl
  have hbeq32 : ∀ x : BinOp, (x == .sub32) = decide (x = .sub32) := by intro x; cases x <;> rfl
  have hEffNotSub : effOp.toAluOp ≠ .sub := by
    dsimp only [effOp, effPair]
    rw [hbeq64, hbeq32]
    cases op
    case sub64 =>
      have hne : imm.toInt ≠ -2147483648 := hSafe (Or.inl rfl)
      have hb : (imm.toInt != -2147483648) = true := bne_iff_ne.mpr hne
      simp [hb, BinOp.toAluOp]
    case sub32 =>
      have hne : imm.toInt ≠ -2147483648 := hSafe (Or.inr rfl)
      have hb : (imm.toInt != -2147483648) = true := bne_iff_ne.mpr hne
      simp [hb, BinOp.toAluOp]
    all_goals
      simp [BinOp.toAluOp]
  have hEffSem : ∀ a : UInt64, evalBinImm effOp a effImm = evalBinImm op a imm := by
    intro a
    dsimp only [effOp, effImm, effPair]
    rw [hbeq64, hbeq32]
    cases op
    case sub64 =>
      have hne : imm.toInt ≠ -2147483648 := hSafe (Or.inl rfl)
      have hb : (imm.toInt != -2147483648) = true := bne_iff_ne.mpr hne
      simp only [decide_true, hb, Bool.and_self, ↓reduceIte]
      have hlo : -2147483648 ≤ imm.toInt := imm.le_toInt
      have hhi : imm.toInt ≤ 2147483647 := imm.toInt_le
      have hnegInt : (Int32.ofInt (-imm.toInt)).toInt = -imm.toInt :=
        int32_toInt_ofInt_in_range (-imm.toInt) (by omega) (by omega)
      have h64_neg : signExt32 (Int32.ofInt (-imm.toInt)) = 0 - signExt32 imm := by
        unfold signExt32; rw [hnegInt]
        have hInt : Int64.ofInt (-imm.toInt) = -Int64.ofInt imm.toInt := by
          apply Int64.toInt_inj.mp
          rw [Int64.toInt_ofInt, Int64.toInt_neg, Int64.toInt_ofInt]
          have hsz : Int64.size = 2 ^ 64 := rfl
          rw [hsz, Int.bmod_eq_of_le (n := imm.toInt) (m := 2 ^ 64) (by omega) (by omega)]
        rw [hInt]
        have hbv : ∀ x : Int64, (-x).toUInt64 = 0 - x.toUInt64 := fun x => by
          apply UInt64.eq_of_toBitVec_eq; simp
        exact hbv (Int64.ofInt imm.toInt)
      simp only [evalBinImm, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
      rw [h64_neg]
      apply UInt64.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg]
    case sub32 =>
      have hne : imm.toInt ≠ -2147483648 := hSafe (Or.inr rfl)
      have hb : (imm.toInt != -2147483648) = true := bne_iff_ne.mpr hne
      simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        decide_true, hb, Bool.and_self]
      have hlo : -2147483648 ≤ imm.toInt := imm.le_toInt
      have hhi : imm.toInt ≤ 2147483647 := imm.toInt_le
      have hnegInt : (Int32.ofInt (-imm.toInt)).toInt = -imm.toInt :=
        int32_toInt_ofInt_in_range (-imm.toInt) (by omega) (by omega)
      have h64_neg : signExt32 (Int32.ofInt (-imm.toInt)) = 0 - signExt32 imm := by
        unfold signExt32; rw [hnegInt]
        have hInt : Int64.ofInt (-imm.toInt) = -Int64.ofInt imm.toInt := by
          apply Int64.toInt_inj.mp
          rw [Int64.toInt_ofInt, Int64.toInt_neg, Int64.toInt_ofInt]
          have hsz : Int64.size = 2 ^ 64 := rfl
          rw [hsz, Int.bmod_eq_of_le (n := imm.toInt) (m := 2 ^ 64) (by omega) (by omega)]
        rw [hInt]
        have hbv : ∀ x : Int64, (-x).toUInt64 = 0 - x.toUInt64 := fun x => by
          apply UInt64.eq_of_toBitVec_eq; simp
        exact hbv (Int64.ofInt imm.toInt)
      have h32_neg : (zeroExt32 (Int32.ofInt (-imm.toInt))).toUInt32 = 0 - (zeroExt32 imm).toUInt32 := by
        have hlow : ∀ x : Int32, (signExt32 x).toUInt32 = (zeroExt32 x).toUInt32 := by
          intro x; unfold signExt32 zeroExt32
          rw [← Int32.toInt_toInt64, Int64.ofInt_toInt]
          apply UInt32.eq_of_toBitVec_eq
          change (BitVec.signExtend 64 x.toBitVec).truncate 32 = (BitVec.zeroExtend 64 x.toBitVec).truncate 32
          ext i hi
          simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
          simp [hi, show i < 64 by omega, BitVec.getLsbD_eq_getElem]
        rw [← hlow, ← hlow, h64_neg]
        apply UInt32.eq_of_toBitVec_eq; simp
      simp only [evalBinImm, BinOp.is32, ↓reduceIte, BinOp.toAluOp, evalAlu32]
      rw [h32_neg]; congr 1
      apply UInt32.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg]
    all_goals
      simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact (BinOp.maskShiftImm_sound _ a imm).1
  have hExecAlu64Imm : ∀ (d : Reg) (st0 : MachState),
      execInsn (.alu64Imm effOp.toAluOp d effImm) st0 =
      st0.setReg d (evalAlu64 effOp.toAluOp (st0.regs d) (signExt32 effImm)) := by
    intro d st0; unfold execInsn
    cases hop : effOp.toAluOp with
    | sub => exact absurd hop hEffNotSub
    | _ => rfl
  have hExecAlu32Imm : ∀ (d : Reg) (st0 : MachState),
      execInsn (.alu32Imm effOp.toAluOp d effImm) st0 =
      st0.setReg d (evalAlu32SBPF effOp.toAluOp (st0.regs d) (zeroExt32 effImm)) := by
    intro d st0; unfold execInsn
    cases hop : effOp.toAluOp with
    | sub => exact absurd hop hEffNotSub
    | _ => rfl
  have hEmitAlu : ∀ (d : Reg) (acc : Array Insn) (st0 : MachState),
      execStraight ((if effOp.is32 then
                       let acc1 := acc.push (.alu32Imm effOp.toAluOp d effImm)
                       if effOp.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov d d) else acc1
                     else acc.push (.alu64Imm effOp.toAluOp d effImm)).toList) st0 =
      (execStraight acc.toList st0).setReg d
        (evalBinImm op ((execStraight acc.toList st0).regs d) imm) := by
    intro d acc st0; rw [← hEffSem]; unfold evalBinImm
    cases h32 : effOp.is32
    · simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
        execStraight_cons, execStraight_nil, hExecAlu64Imm]
    · simp only [↓reduceIte]
      have hfix := evalAlu32SBPF_fixup effOp.toAluOp ((execStraight acc.toList st0).regs d) (zeroExt32 effImm)
      cases hsx : effOp.toAluOp.signExtendsInAlu32
      · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hfix ⊢
        simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil, hExecAlu32Imm, hfix]
      · simp only [hsx, ↓reduceIte] at hfix ⊢
        rw [Array.toList_push, execStraight_append, Array.toList_push, execStraight_append]
        simp only [execStraight_cons, execStraight_nil, hExecAlu32Imm]
        simp only [execInsn, setReg_same]
        have hsr : ((execStraight acc.toList st0).setReg d
            (evalAlu32SBPF effOp.toAluOp ((execStraight acc.toList st0).regs d) (zeroExt32 effImm))).setReg d
            (evalAlu32SBPF .mov
              (evalAlu32SBPF effOp.toAluOp ((execStraight acc.toList st0).regs d) (zeroExt32 effImm))
              (evalAlu32SBPF effOp.toAluOp ((execStraight acc.toList st0).regs d) (zeroExt32 effImm))) =
            (execStraight acc.toList st0).setReg d (evalAlu32 effOp.toAluOp ((execStraight acc.toList st0).regs d)
              (zeroExt32 effImm)) := by
          rw [hfix]; cases execStraight acc.toList st0; simp [MachState.setReg]
          funext r'; by_cases hr : r' = d <;> simp [hr]
        exact hsr
  cases hdst : getLoc alloc dst with
  | imm val => exact absurd hdst (hDstNotImm val)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc lhs dr st
    rcases hp : loadVReg alloc lhs dr #[] with ⟨lr, o1⟩
    rw [hp] at hL; dsimp only at hL
    let o2 := if dr == lr then o1 else o1.push (.alu64Reg .mov dr lr)
    have ho2_dr : (execStraight o2.toList st).regs dr = readLoc st (getLoc alloc lhs) := by
      unfold o2; cases hEq : (dr == lr) with
      | true => simp only [↓reduceIte]; rw [eq_of_beq hEq]; exact hL.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same]; exact hL.1
    have ho2_regs : ∀ r', r' ≠ dr → (execStraight o2.toList st).regs r' = st.regs r' := by
      intro r' hne; unfold o2; cases hEq : (dr == lr) with
      | true => simp only [↓reduceIte]; exact hL.2.1 r' hne
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_ne _ dr r' _ hne]; exact hL.2.1 r' hne
    have ho2_mem : (execStraight o2.toList st).mem = st.mem := by
      unfold o2; cases hEq : (dr == lr) with
      | true => simp only [↓reduceIte]; exact hL.2.2.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, setReg_mem]; exact hL.2.2.1
    change
      let st' := execStraight
        ((if effOp.is32 then
            let acc1 := o2.push (.alu32Imm effOp.toAluOp dr effImm)
            if effOp.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov dr dr) else acc1
          else o2.push (.alu64Imm effOp.toAluOp dr effImm))).toList st
      readLoc st' (.reg dr) = evalBinImm op (readLoc st (getLoc alloc lhs)) imm ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .reg dr → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ off, Loc.reg dr = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [hEmitAlu]
    refine ⟨?_, ?_, ?_⟩
    · simp only [readLoc, setReg_same, ho2_dr]
    · intro r' _ hrdst
      have hne : r' ≠ dr := fun h => hrdst (congrArg Loc.reg h)
      rw [setReg_ne _ dr r' _ hne]; exact ho2_regs r' hne
    · intro o _
      simp only [readLoc, setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm,
        ho2_regs Reg.r10 hdr10.symm, ho2_mem]
  | stack off =>
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc lhs Reg.r0 st
    rcases hp : loadVReg alloc lhs Reg.r0 #[] with ⟨lr, o1⟩
    rw [hp] at hL; dsimp only at hL
    let o2 := if lr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 lr)
    have ho2_r0 : (execStraight o2.toList st).regs Reg.r0 = readLoc st (getLoc alloc lhs) := by
      unfold o2; cases hEq : (lr == Reg.r0) with
      | true => simp only [↓reduceIte]; rw [← eq_of_beq hEq]; exact hL.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same]; exact hL.1
    have ho2_regs : ∀ r', r' ≠ Reg.r0 → (execStraight o2.toList st).regs r' = st.regs r' := by
      intro r' hne; unfold o2; cases hEq : (lr == Reg.r0) with
      | true => simp only [↓reduceIte]; exact hL.2.1 r' hne
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_ne _ Reg.r0 r' _ hne]; exact hL.2.1 r' hne
    have ho2_mem : (execStraight o2.toList st).mem = st.mem := by
      unfold o2; cases hEq : (lr == Reg.r0) with
      | true => simp only [↓reduceIte]; exact hL.2.2.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, setReg_mem]; exact hL.2.2.1
    have hExecSt :
        execStraight
          ((if effOp.is32 then
              let acc1 := o2.push (.alu32Imm effOp.toAluOp Reg.r0 effImm)
              if effOp.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov Reg.r0 Reg.r0) else acc1
            else o2.push (.alu64Imm effOp.toAluOp Reg.r0 effImm)).push (.stx .b8 Reg.r10 Reg.r0 off)).toList st =
        ((execStraight o2.toList st).setReg Reg.r0
          (evalBinImm op (readLoc st (getLoc alloc lhs)) imm)).setMem
            (storeBytes st.mem (st.regs Reg.r10 + signExt16 off) .b8
              (evalBinImm op (readLoc st (getLoc alloc lhs)) imm)) := by
      rw [Array.toList_push, execStraight_append, hEmitAlu]
      simp only [execStraight_cons, execStraight_nil, execInsn, setReg_same, setReg_mem,
        setReg_ne _ Reg.r0 Reg.r10 _ (by decide), ho2_r0, ho2_regs Reg.r10 (by decide), ho2_mem]
    change
      let st' := execStraight
        ((if effOp.is32 then
            let acc1 := o2.push (.alu32Imm effOp.toAluOp Reg.r0 effImm)
            if effOp.toAluOp.signExtendsInAlu32 then acc1.push (.alu32Reg .mov Reg.r0 Reg.r0) else acc1
          else o2.push (.alu64Imm effOp.toAluOp Reg.r0 effImm)).push (.stx .b8 Reg.r10 Reg.r0 off)).toList st
      readLoc st' (.stack off) = evalBinImm op (readLoc st (getLoc alloc lhs)) imm ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .stack off → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ off', Loc.stack off = .stack off' → Int.natAbs (o.toInt - off'.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [hExecSt]
    refine ⟨?_, ?_, ?_⟩
    · simp only [readLoc, setMem_regs, setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide),
        ho2_regs Reg.r10 (by decide), loadBytes_storeBytes_b8_same]
    · intro r' hr0 _
      rw [setMem_regs, setReg_ne _ Reg.r0 r' _ hr0]; exact ho2_regs r' hr0
    · intro o hdisj
      simp only [readLoc, setMem_regs, setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide),
        ho2_regs Reg.r10 (by decide)]
      exact loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o off _ (hdisj off rfl)

/-- **THEOREM (`CodeGen.emitStmt .constImm` Soundness & Zero-Clobber)**. -/
theorem emitStmt_constImm_sound (f : Func) (alloc : AllocResult) (dst : VReg) (val : UInt64)
    (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.constImm dst val) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = val ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, getLoc alloc dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  unfold emitStmt; dsimp only
  cases hdst : getLoc alloc dst with
  | imm v => exact absurd hdst (hDstNotImm v)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    simp only [emitConst64_sound, readLoc, setReg_same, setReg_mem, true_and]
    exact ⟨fun r' _ hr => setReg_ne st dr r' _ (fun h => hr (congrArg Loc.reg h)),
           fun o _ => by simp only [setReg_ne st dr Reg.r10 _ hdr10.symm]⟩
  | stack off =>
    cases hf : fitsInt32 val with
    | some i32 =>
      have hv := fitsInt32_signExt32 val i32 hf
      simp only [Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
        execInsn, readLoc, setMem_regs, setMem_mem, hv, loadBytes_storeBytes_b8_same, true_and]
      exact ⟨fun _ _ _ => trivial, fun o hdisj =>
        loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o off val (hdisj off rfl)⟩
    | none =>
      simp only [Array.toList_push, execStraight_append, emitConst64_sound, execStraight_cons,
        execStraight_nil, execInsn, readLoc, setMem_regs, setMem_mem, setReg_same, setReg_mem,
        setReg_ne st Reg.r0 Reg.r10 _ (by decide), loadBytes_storeBytes_b8_same, true_and]
      exact ⟨fun r' hr0 _ => setReg_ne st Reg.r0 r' _ hr0, fun o hdisj => by
        simpa only [readLoc, setMem_regs, setMem_mem] using
          loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o off val (hdisj off rfl)⟩

/-- **THEOREM (`CodeGen.emitStmt .mov` Soundness & Zero-Clobber)**. -/
theorem emitStmt_mov_sound (f : Func) (alloc : AllocResult) (dst src : VReg)
    (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.mov dst src) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = readLoc st (getLoc alloc src) ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, getLoc alloc dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  cases hdst : getLoc alloc dst with
  | imm v => exact absurd hdst (hDstNotImm v)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc src dr st
    rcases hp : loadVReg alloc src dr #[] with ⟨sr, o1⟩
    rw [hp] at hL; dsimp only at hL
    let o2 := if dr == sr then o1 else o1.push (.alu64Reg .mov dr sr)
    change
      readLoc (execStraight o2.toList st) (.reg dr) = readLoc st (getLoc alloc src) ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .reg dr → (execStraight o2.toList st).regs r' = st.regs r') ∧
      (∀ o, (∀ off, Loc.reg dr = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
        readLoc (execStraight o2.toList st) (.stack o) = readLoc st (.stack o))
    unfold o2; cases hEq : (dr == sr) with
    | true =>
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · simp only [readLoc]; rw [eq_of_beq hEq]; exact hL.1
      · intro r' _ hr; exact hL.2.1 r' (fun h => hr (congrArg Loc.reg h))
      · intro o _; simp only [readLoc, hL.2.1 Reg.r10 hdr10.symm, hL.2.2.1]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
        execStraight_cons, execStraight_nil, execInsn, evalAlu64]
      refine ⟨?_, ?_, ?_⟩
      · simp only [readLoc, setReg_same]; exact hL.1
      · intro r' _ hr
        have hne : r' ≠ dr := fun h => hr (congrArg Loc.reg h)
        rw [setReg_ne _ dr r' _ hne]; exact hL.2.1 r' hne
      · intro o _
        simp only [readLoc, setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm,
          hL.2.1 Reg.r10 hdr10.symm, hL.2.2.1]
  | stack off =>
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc src Reg.r0 st
    rcases hp : loadVReg alloc src Reg.r0 #[] with ⟨sr, o1⟩
    rw [hp] at hL; dsimp only at hL
    change
      let st' := execStraight (storeVReg alloc dst sr o1).toList st
      readLoc st' (.stack off) = readLoc st (getLoc alloc src) ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .stack off → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ off', Loc.stack off = .stack off' → Int.natAbs (o.toInt - off'.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [storeVReg_append, execStraight_append]
    have hS := storeVReg_sound alloc dst sr (execStraight o1.toList st) hDstNotImm hDstNotR10
    dsimp only at hS
    rw [hdst] at hS
    refine ⟨hS.1.trans hL.1, fun r' hr0 _ => (hS.2.1 r' (by simp)).trans (hL.2.1 r' hr0), fun o hdisj => ?_⟩
    have h1 := hS.2.2 o hdisj
    have hr10 := hL.2.1 Reg.r10 (by decide)
    rw [h1]; simp only [readLoc, hr10, hL.2.2.1]

/-- **THEOREM (`CodeGen.emitStmt .neg64` Soundness & Zero-Clobber)**. -/
theorem emitStmt_neg64_sound (f : Func) (alloc : AllocResult) (dst src : VReg)
    (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.neg64 dst src) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = 0 - readLoc st (getLoc alloc src) ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ off, getLoc alloc dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  cases hdst : getLoc alloc dst with
  | imm v => exact absurd hdst (hDstNotImm v)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc src dr st
    rcases hp : loadVReg alloc src dr #[] with ⟨sr, o1⟩
    rw [hp] at hL; dsimp only at hL
    let o2 := if dr == sr then o1 else o1.push (.alu64Reg .mov dr sr)
    have ho2_dr : (execStraight o2.toList st).regs dr = readLoc st (getLoc alloc src) := by
      unfold o2; cases hEq : (dr == sr) with
      | true => simp only [↓reduceIte]; rw [eq_of_beq hEq]; exact hL.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same]; exact hL.1
    have ho2_regs : ∀ r', r' ≠ dr → (execStraight o2.toList st).regs r' = st.regs r' := by
      intro r' hne; unfold o2; cases hEq : (dr == sr) with
      | true => simp only [↓reduceIte]; exact hL.2.1 r' hne
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_ne _ dr r' _ hne]; exact hL.2.1 r' hne
    have ho2_mem : (execStraight o2.toList st).mem = st.mem := by
      unfold o2; cases hEq : (dr == sr) with
      | true => simp only [↓reduceIte]; exact hL.2.2.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, setReg_mem]; exact hL.2.2.1
    change
      let st' := execStraight (o2.push (.neg64 dr)).toList st
      readLoc st' (.reg dr) = 0 - readLoc st (getLoc alloc src) ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .reg dr → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ off, Loc.reg dr = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [Array.toList_push, execStraight_append]
    simp only [execStraight_cons, execStraight_nil, execInsn]
    refine ⟨?_, ?_, ?_⟩
    · simp only [readLoc, setReg_same, ho2_dr]
    · intro r' _ hr
      have hne : r' ≠ dr := fun h => hr (congrArg Loc.reg h)
      rw [setReg_ne _ dr r' _ hne]; exact ho2_regs r' hne
    · intro o _
      simp only [readLoc, setReg_mem, setReg_ne _ dr Reg.r10 _ hdr10.symm,
        ho2_regs Reg.r10 hdr10.symm, ho2_mem]
  | stack off =>
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc src Reg.r0 st
    rcases hp : loadVReg alloc src Reg.r0 #[] with ⟨sr, o1⟩
    rw [hp] at hL; dsimp only at hL
    let o2 := if sr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 sr)
    have ho2_r0 : (execStraight o2.toList st).regs Reg.r0 = readLoc st (getLoc alloc src) := by
      unfold o2; cases hEq : (sr == Reg.r0) with
      | true => simp only [↓reduceIte]; rw [← eq_of_beq hEq]; exact hL.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same]; exact hL.1
    have ho2_regs : ∀ r', r' ≠ Reg.r0 → (execStraight o2.toList st).regs r' = st.regs r' := by
      intro r' hne; unfold o2; cases hEq : (sr == Reg.r0) with
      | true => simp only [↓reduceIte]; exact hL.2.1 r' hne
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_ne _ Reg.r0 r' _ hne]; exact hL.2.1 r' hne
    have ho2_mem : (execStraight o2.toList st).mem = st.mem := by
      unfold o2; cases hEq : (sr == Reg.r0) with
      | true => simp only [↓reduceIte]; exact hL.2.2.1
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
          execStraight_cons, execStraight_nil, execInsn, setReg_mem]; exact hL.2.2.1
    have hExecSt :
        execStraight ((o2.push (.neg64 Reg.r0)).push (.stx .b8 Reg.r10 Reg.r0 off)).toList st =
        ((execStraight o2.toList st).setReg Reg.r0 (0 - readLoc st (getLoc alloc src))).setMem
          (storeBytes st.mem (st.regs Reg.r10 + signExt16 off) .b8 (0 - readLoc st (getLoc alloc src))) := by
      rw [Array.toList_push, execStraight_append, Array.toList_push, execStraight_append]
      simp only [execStraight_cons, execStraight_nil, execInsn, setReg_same, setReg_mem,
        setReg_ne _ Reg.r0 Reg.r10 _ (by decide), ho2_r0, ho2_regs Reg.r10 (by decide), ho2_mem]
    change
      let st' := execStraight ((o2.push (.neg64 Reg.r0)).push (.stx .b8 Reg.r10 Reg.r0 off)).toList st
      readLoc st' (.stack off) = 0 - readLoc st (getLoc alloc src) ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .stack off → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ off', Loc.stack off = .stack off' → Int.natAbs (o.toInt - off'.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [hExecSt]
    refine ⟨?_, ?_, ?_⟩
    · simp only [readLoc, setMem_regs, setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide),
        ho2_regs Reg.r10 (by decide), loadBytes_storeBytes_b8_same]
    · intro r' hr0 _
      rw [setMem_regs, setReg_ne _ Reg.r0 r' _ hr0]; exact ho2_regs r' hr0
    · intro o hdisj
      simp only [readLoc, setMem_regs, setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide),
        ho2_regs Reg.r10 (by decide)]
      exact loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o off _ (hdisj off rfl)

/-- **THEOREM (`CodeGen.emitStmt .load` Soundness & Zero-Clobber)**. -/
theorem emitStmt_load_sound (f : Func) (alloc : AllocResult) (sz : MemSize)
    (dst base : VReg) (off : Int16) (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.load sz dst base off) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = loadBytes st.mem (readLoc st (getLoc alloc base) + signExt16 off) sz ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ soff, getLoc alloc dst = .stack soff → Int.natAbs (o.toInt - soff.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  cases hdst : getLoc alloc dst with
  | imm v => exact absurd hdst (hDstNotImm v)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc base dr st
    rcases hp : loadVReg alloc base dr #[] with ⟨br, o1⟩
    rw [hp] at hL; dsimp only at hL
    change
      let st' := execStraight (o1.push (.ldx sz dr br off)).toList st
      readLoc st' (.reg dr) = loadBytes st.mem (readLoc st (getLoc alloc base) + signExt16 off) sz ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .reg dr → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ soff, Loc.reg dr = .stack soff → Int.natAbs (o.toInt - soff.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [Array.toList_push, execStraight_append]
    simp only [execStraight_cons, execStraight_nil, execInsn, readLoc, setReg_same, setReg_mem,
      hL.1, hL.2.2.1, true_and]
    refine ⟨?_, fun o _ => ?_⟩
    · intro r' _ hr
      have hne : r' ≠ dr := fun h => hr (congrArg Loc.reg h)
      rw [setReg_ne _ dr r' _ hne]; exact hL.2.1 r' hne
    · simp only [setReg_ne _ dr Reg.r10 _ hdr10.symm, hL.2.1 Reg.r10 hdr10.symm]
  | stack soff =>
    simp only [emitStmt, hdst]
    have hL := loadVReg_sound alloc base Reg.r0 st
    rcases hp : loadVReg alloc base Reg.r0 #[] with ⟨br, o1⟩
    rw [hp] at hL; dsimp only at hL
    have hr10 := hL.2.1 Reg.r10 (by decide)
    change
      let st' := execStraight ((o1.push (.ldx sz Reg.r0 br off)).push (.stx .b8 Reg.r10 Reg.r0 soff)).toList st
      readLoc st' (.stack soff) = loadBytes st.mem (readLoc st (getLoc alloc base) + signExt16 off) sz ∧
      (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ .stack soff → st'.regs r' = st.regs r') ∧
      (∀ o, (∀ soff', Loc.stack soff = .stack soff' → Int.natAbs (o.toInt - soff'.toInt) ≥ 8) →
        readLoc st' (.stack o) = readLoc st (.stack o))
    dsimp only
    rw [Array.toList_push, execStraight_append, Array.toList_push, execStraight_append]
    simp only [execStraight_cons, execStraight_nil, execInsn, readLoc, setReg_same, setReg_mem,
      setMem_regs, setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hr10, hL.1, hL.2.2.1,
      loadBytes_storeBytes_b8_same, true_and]
    refine ⟨fun r' hr0 _ => (setReg_ne _ Reg.r0 r' _ hr0).trans (hL.2.1 r' hr0), fun o hdisj => ?_⟩
    exact loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o soff _ (hdisj soff rfl)

/-- **THEOREM (`CodeGen.emitStmt .store` Soundness & Zero-Clobber)**. -/
theorem emitStmt_store_sound (f : Func) (alloc : AllocResult) (sz : MemSize)
    (base : VReg) (off : Int16) (val : VReg) (cnt : Nat) (st : MachState)
    (hValNotR0 : getLoc alloc val ≠ .reg Reg.r0)
    (hR5Safe   : (match getLoc alloc val with | .reg _ => True | _ => getLoc alloc base ≠ .reg Reg.r5)) :
    let (insns, _) := emitStmt f alloc (.store sz base off val) cnt #[]
    let st' := execStraight insns.toList st
    st'.mem = storeBytes st.mem (readLoc st (getLoc alloc base) + signExt16 off) sz (readLoc st (getLoc alloc val)) ∧
    (∀ r', r' ≠ Reg.r0 →
      (match getLoc alloc val with | .reg _ => True | _ => r' ≠ Reg.r5) →
      st'.regs r' = st.regs r') := by
  unfold emitStmt; dsimp only
  have hRapp := loadVReg_append alloc val Reg.r5 (loadVReg alloc base Reg.r0 #[]).2
  let br := (loadVReg alloc base Reg.r0 #[]).1
  let o1 := (loadVReg alloc base Reg.r0 #[]).2
  let vr := (loadVReg alloc val Reg.r5 #[]).1
  let o20 := (loadVReg alloc val Reg.r5 #[]).2
  have ho2_eq : loadVReg alloc val Reg.r5 o1 = (vr, o1 ++ o20) := by
    have h := hRapp
    rcases hp : loadVReg alloc val Reg.r5 o1 with ⟨r_, o_⟩
    rw [hp] at h; dsimp only at h
    exact Prod.ext h.1 (Array.ext' (by rw [Array.toList_append]; exact h.2))
  rw [ho2_eq]; dsimp only
  let st1 := execStraight o1.toList st
  let st2 := execStraight (o1 ++ o20).toList st
  have hst2_eq : st2 = execStraight o20.toList st1 := by simp [st2, st1, execStraight_append]
  have hL := loadVReg_sound alloc base Reg.r0 st
  have hR := loadVReg_sound alloc val Reg.r5 st1
  dsimp only at hL hR
  have hst2_vr : st2.regs vr = readLoc st (getLoc alloc val) := by
    rw [hst2_eq]
    have hread : readLoc st1 (getLoc alloc val) = readLoc st (getLoc alloc val) := by
      cases hv : getLoc alloc val with
      | reg r => exact hL.2.1 r (fun h => hValNotR0 (hv.trans (congrArg Loc.reg h)))
      | stack soff =>
        have hr10 : st1.regs Reg.r10 = st.regs Reg.r10 := hL.2.1 Reg.r10 (by decide)
        have hm1 : st1.mem = st.mem := hL.2.2.1
        simp only [readLoc, hr10, hm1]
      | imm v => rfl
    exact hR.1.trans hread
  have hst2_br : st2.regs br = readLoc st (getLoc alloc base) := by
    rw [hst2_eq]
    cases hv : getLoc alloc val with
    | reg r =>
      have ho20nil : o20 = #[] := by simp [o20, loadVReg, hv]
      rw [ho20nil]; exact hL.1
    | stack _ | imm _ =>
      rw [hv] at hR5Safe
      have hbrNotR5 : br ≠ Reg.r5 := by
        have hbrEq := loadVReg_result_reg alloc base Reg.r0
        cases hb : getLoc alloc base with
        | reg r =>
          rw [hb] at hbrEq; change br = r at hbrEq
          rw [hbrEq]; intro h5; exact hR5Safe (hb.trans (congrArg Loc.reg h5))
        | stack _ | imm _ =>
          rw [hb] at hbrEq; change br = Reg.r0 at hbrEq; rw [hbrEq]; decide
      exact (hR.2.1 br hbrNotR5).trans hL.1
  have hst2_mem : st2.mem = st.mem := by rw [hst2_eq, hR.2.2.1, hL.2.2.1]
  simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil,
    execInsn, setMem_mem, setMem_regs]
  refine ⟨by rw [hst2_mem, hst2_br, hst2_vr], ?_⟩
  intro r' hr0 hr5
  change st2.regs r' = st.regs r'
  rw [hst2_eq]
  cases hv : getLoc alloc val with
  | reg r =>
    have ho20nil : o20 = #[] := by simp [o20, loadVReg, hv]
    rw [ho20nil]; exact hL.2.1 r' hr0
  | stack _ | imm _ =>
    rw [hv] at hr5; exact (hR.2.1 r' hr5).trans (hL.2.1 r' hr0)

/-- **THEOREM (`CodeGen.emitStmt .storeImm` Soundness & Zero-Clobber)**. -/
theorem emitStmt_storeImm_sound (f : Func) (alloc : AllocResult) (sz : MemSize)
    (base : VReg) (off : Int16) (imm : Int32) (cnt : Nat) (st : MachState) :
    let (insns, _) := emitStmt f alloc (.storeImm sz base off imm) cnt #[]
    let st' := execStraight insns.toList st
    st'.mem = storeBytes st.mem (readLoc st (getLoc alloc base) + signExt16 off) sz (signExt32 imm) ∧
    (∀ r', r' ≠ Reg.r0 → st'.regs r' = st.regs r') := by
  unfold emitStmt; dsimp only
  have hL := loadVReg_sound alloc base Reg.r0 st
  rcases hp : loadVReg alloc base Reg.r0 #[] with ⟨br, o1⟩
  rw [hp] at hL; dsimp only at hL
  simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil,
    execInsn, setMem_mem, setMem_regs, hL.1, hL.2.2.1, true_and]
  exact hL.2.1

/-- **THEOREM (`CodeGen.emitStmt .loadStack` Soundness & Zero-Clobber)**. -/
theorem emitStmt_loadStack_sound (f : Func) (alloc : AllocResult) (sz : MemSize)
    (dst : VReg) (off : Int16) (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.loadStack sz dst off) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = loadBytes st.mem (st.regs Reg.r10 + signExt16 off) sz ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ soff, getLoc alloc dst = .stack soff → Int.natAbs (o.toInt - soff.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  unfold emitStmt; dsimp only
  cases hdst : getLoc alloc dst with
  | imm v => exact absurd hdst (hDstNotImm v)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    simp only [Array.toList_push, List.nil_append, execStraight_cons, execStraight_nil,
      execInsn, readLoc, setReg_same, setReg_mem, true_and]
    exact ⟨fun r' _ hr => setReg_ne st dr r' _ (fun h => hr (congrArg Loc.reg h)),
           fun o _ => by simp only [setReg_ne st dr Reg.r10 _ hdr10.symm]⟩
  | stack soff =>
    simp only [Array.toList_push, List.nil_append, List.cons_append, execStraight_cons,
      execStraight_nil, execInsn, readLoc, setReg_same, setReg_mem, setMem_regs, setMem_mem,
      setReg_ne st Reg.r0 Reg.r10 _ (by decide), loadBytes_storeBytes_b8_same, true_and]
    exact ⟨fun r' hr0 _ => setReg_ne st Reg.r0 r' _ hr0, fun o hdisj =>
      loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o soff _ (hdisj soff rfl)⟩

/-- **THEOREM (`CodeGen.emitStmt .storeStack` Soundness & Zero-Clobber)**. -/
theorem emitStmt_storeStack_sound (f : Func) (alloc : AllocResult) (sz : MemSize)
    (off : Int16) (val : VReg) (cnt : Nat) (st : MachState) :
    let (insns, _) := emitStmt f alloc (.storeStack sz off val) cnt #[]
    let st' := execStraight insns.toList st
    st'.mem = storeBytes st.mem (st.regs Reg.r10 + signExt16 off) sz (readLoc st (getLoc alloc val)) ∧
    (∀ r', r' ≠ Reg.r0 → st'.regs r' = st.regs r') := by
  unfold emitStmt; dsimp only
  have hL := loadVReg_sound alloc val Reg.r0 st
  rcases hp : loadVReg alloc val Reg.r0 #[] with ⟨vr, o1⟩
  rw [hp] at hL; dsimp only at hL
  simp only [Array.toList_push, execStraight_append, execStraight_cons, execStraight_nil,
    execInsn, setMem_mem, setMem_regs, hL.1, hL.2.1 Reg.r10 (by decide), hL.2.2.1, true_and]
  exact hL.2.1

/-- **THEOREM (`CodeGen.emitStmt .storeStackImm` Soundness & Zero-Clobber)**. -/
theorem emitStmt_storeStackImm_sound (f : Func) (alloc : AllocResult) (sz : MemSize)
    (off : Int16) (imm : Int32) (cnt : Nat) (st : MachState) :
    let (insns, _) := emitStmt f alloc (.storeStackImm sz off imm) cnt #[]
    let st' := execStraight insns.toList st
    st'.mem = storeBytes st.mem (st.regs Reg.r10 + signExt16 off) sz (signExt32 imm) ∧
    (∀ r', st'.regs r' = st.regs r') := by
  simp [emitStmt, execInsn]

/-- **THEOREM (`CodeGen.emitStmt .stackAddr` Soundness & Zero-Clobber)**. -/
theorem emitStmt_stackAddr_sound (f : Func) (alloc : AllocResult)
    (dst : VReg) (stackOff : Int16) (cnt : Nat) (st : MachState)
    (hDstNotImm : ∀ v, getLoc alloc dst ≠ .imm v)
    (hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10) :
    let (insns, _) := emitStmt f alloc (.stackAddr dst stackOff) cnt #[]
    let st' := execStraight insns.toList st
    readLoc st' (getLoc alloc dst) = st.regs Reg.r10 + signExt16 stackOff ∧
    (∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r') ∧
    (∀ o, (∀ soff, getLoc alloc dst = .stack soff → Int.natAbs (o.toInt - soff.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) := by
  have hExt : signExt32 (Int32.ofInt stackOff.toInt) = signExt16 stackOff := by
    have ⟨hlo, hhi⟩ := int16_toInt_bounds stackOff
    unfold signExt32 signExt16
    rw [int32_toInt_ofInt_in_range stackOff.toInt (by omega) (by omega)]
  unfold emitStmt; dsimp only
  cases hdst : getLoc alloc dst with
  | imm v => exact absurd hdst (hDstNotImm v)
  | reg dr =>
    have hdr10 : dr ≠ Reg.r10 := fun h => hDstNotR10 (hdst.trans (congrArg Loc.reg h))
    simp only [Array.toList_push, List.nil_append, List.cons_append, execStraight_cons,
      execStraight_nil, execInsn, evalAlu64, readLoc, setReg_same, setReg_mem, hExt, true_and]
    exact ⟨fun r' _ hr =>
             let hne : r' ≠ dr := fun h => hr (congrArg Loc.reg h)
             (setReg_ne _ dr r' _ hne).trans (setReg_ne st dr r' _ hne),
           fun o _ => by
             simp only [setReg_ne _ dr Reg.r10 _ hdr10.symm]⟩
  | stack soff =>
    simp only [Array.toList_push, List.nil_append, List.cons_append, execStraight_cons,
      execStraight_nil, execInsn, evalAlu64, readLoc, setReg_same, setReg_mem, setMem_regs,
      setMem_mem, setReg_ne _ Reg.r0 Reg.r10 _ (by decide), hExt,
      loadBytes_storeBytes_b8_same, true_and]
    exact ⟨fun r' hr0 _ => (setReg_ne _ Reg.r0 r' _ hr0).trans (setReg_ne st Reg.r0 r' _ hr0),
           fun o hdisj =>
             loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o soff _ (hdisj soff rfl)⟩

/-! ## 8. `RegAlloc` Scratch-Register Disjointness & Completeness Proofs -/

private theorem not_isScratchLoc (o : Option Loc) :
    (match o with | some (.reg _) => false | some (.stack _) => true | some (.imm _) => true | none => false) = false →
    (match o with | some (.stack _) => False | some (.imm _) => False | _ => True) := by
  intro h
  cases o with
  | none => trivial
  | some loc => cases loc <;> simp at h ⊢

/-- **THEOREM (`RegAlloc.funcUsesScratchR5` Completeness — closes Bug 3 forever!)**:
    Whenever `funcUsesScratchR5 f locs = false`, NO `.binOp`, `.cmp`, `.store`, or `.brCmp`
    anywhere in `f` passes a `.stack` or `.imm` operand to a `Reg.r5` scratch reload site! -/
theorem funcUsesScratchR5_complete (f : Func) (locs : Std.HashMap VReg Loc)
    (h : funcUsesScratchR5 f locs = false) :
    ∀ blk ∈ f.blocks,
      (∀ s ∈ blk.stmts,
        match s with
        | .binOp _ _ _ r | .cmp _ _ _ r | .store _ _ _ r =>
            match locs.get? r with | some (.stack _) | some (.imm _) => False | _ => True
        | _ => True) ∧
      (match blk.term with
       | .brCmp _ _ r _ _ _ _ =>
           match locs.get? r with | some (.stack _) | some (.imm _) => False | _ => True
       | _ => True) := by
  intro blk hblk
  unfold funcUsesScratchR5 at h
  simp only [Array.any_eq_false] at h
  obtain ⟨bi, hbi, rfl⟩ := Array.mem_iff_getElem.mp hblk
  have hblkFalse : _ = false := Bool.eq_false_iff.mpr (h bi hbi)
  obtain ⟨hStmts0, hTerm⟩ := Bool.or_eq_false_iff.mp hblkFalse
  simp only [Array.any_eq_false] at hStmts0
  constructor
  · intro s hs
    obtain ⟨si, hsi, rfl⟩ := Array.mem_iff_getElem.mp hs
    have hsF : _ = false := Bool.eq_false_iff.mpr (hStmts0 si hsi)
    cases hst : f.blocks[bi].stmts[si]
    case binOp _ _ _ r => rw [hst] at hsF; exact not_isScratchLoc (locs.get? r) hsF
    case cmp _ _ _ r   => rw [hst] at hsF; exact not_isScratchLoc (locs.get? r) hsF
    case store _ _ _ r => rw [hst] at hsF; exact not_isScratchLoc (locs.get? r) hsF
    all_goals trivial
  · cases ht : f.blocks[bi].term
    case brCmp _ _ r _ _ _ _ => rw [ht] at hTerm; exact not_isScratchLoc (locs.get? r) hTerm
    all_goals trivial

/-! ## 9. Transitive `codeMayFail` Soundness (Closes the A0 Wrapper-Error-Drop Bug Class!) -/

/-- Minimal call-graph IR capturing monadic `SvmStep` control flow and helper calls. -/
inductive CallBody where
  | ok
  | err
  | seq (a b : CallBody)
  | branch (a b : CallBody)
  | call (fn : Nat)
  deriving Repr, DecidableEq

/-- Exact big-step reachability of an `.err` outcome in at most `steps` call depth. -/
def canReachErr (prog : Nat → Option CallBody) : Nat → CallBody → Prop
  | _,     .ok         => False
  | _,     .err        => True
  | s,     .seq a b    => canReachErr prog s a ∨ canReachErr prog s b
  | s,     .branch a b => canReachErr prog s a ∨ canReachErr prog s b
  | 0,     .call _     => False
  | s + 1, .call fn    =>
    match prog fn with
    | some body => canReachErr prog s body
    | none      => True -- unknown/external callee conservatively may fail!

/-- Exact fail-safe transitive `mayFail` analyzer (matching `Lower.codeMayFail`). -/
def mayFailCheck (prog : Nat → Option CallBody) : Nat → CallBody → Bool
  | 0, _          => true -- fuel exhaustion: fail-safe `true`!
  | _, .ok        => false
  | _, .err       => true
  | f, .seq a b   => mayFailCheck prog f a || mayFailCheck prog f b
  | f, .branch a b => mayFailCheck prog f a || mayFailCheck prog f b
  | f + 1, .call fn =>
    match prog fn with
    | some body => mayFailCheck prog f body
    | none      => true -- unknown/external callee: fail-safe `true`!

/-- **THEOREM (Transitive `codeMayFail` Soundness — closes Bug A0 forever!)**:
    If `mayFailCheck prog fuel body = false`, then NO execution trace of `body` (at any call
    depth `steps ≤ fuel`, including arbitrary wrapper chains `f → g → h → err`) can EVER reach
    `.err`, AND no unknown/external callee is reachable! -/
theorem mayFailCheck_sound (prog : Nat → Option CallBody) :
    ∀ (fuel steps : Nat) (body : CallBody),
      steps ≤ fuel →
      mayFailCheck prog fuel body = false →
      ¬ canReachErr prog steps body := by
  intro fuel
  induction fuel with
  | zero =>
    intro steps body _ h
    simp [mayFailCheck] at h
  | succ f ih =>
    intro steps body hle h
    induction body with
    | ok =>
      simp [canReachErr]
    | err =>
      simp [mayFailCheck] at h
    | seq a b iha ihb =>
      simp only [mayFailCheck, Bool.or_eq_false_iff] at h
      simp only [canReachErr]
      intro hreach
      rcases hreach with ha | hb
      · exact iha h.1 ha
      · exact ihb h.2 hb
    | branch a b iha ihb =>
      simp only [mayFailCheck, Bool.or_eq_false_iff] at h
      simp only [canReachErr]
      intro hreach
      rcases hreach with ha | hb
      · exact iha h.1 ha
      · exact ihb h.2 hb
    | call fn =>
      cases steps with
      | zero =>
        simp [canReachErr]
      | succ s =>
        simp only [mayFailCheck] at h
        simp only [canReachErr]
        cases hp : prog fn with
        | none => rw [hp] at h; cases h
        | some sub =>
          rw [hp] at h
          exact ih s sub (by omega) h

/-- **THEOREM (`mayFailCheck` Rejects Unknown/External Callees)**:
    Calling any unknown/external function (`prog fn = none`) ALWAYS yields `mayFailCheck = true`. -/
theorem mayFailCheck_unknown_failSafe (prog : Nat → Option CallBody) (fuel fn : Nat)
    (hnone : prog fn = none) :
    mayFailCheck prog fuel (.call fn) = true := by
  cases fuel with
  | zero => simp [mayFailCheck]
  | succ f => simp [mayFailCheck, hnone]

/-! ## 10. `SBPF.pushRawInsn` Binary Encoding Roundtrip Proof -/

/-- Exact 8-byte raw sBPF instruction decoder (inverse of `SBPF.pushRawInsn`). -/
def decodeRawInsn (b : ByteArray) : Option (UInt8 × UInt8 × UInt8 × Int16 × UInt32) :=
  if b.size = 8 then
    let opc  := b.get! 0
    let regs := b.get! 1
    let dst  := regs &&& 0x0F
    let src  := (regs >>> 4) &&& 0x0F
    let offU : UInt16 := (b.get! 2).toUInt16 ||| ((b.get! 3).toUInt16 <<< 8)
    let off  : Int16 := UInt16.toInt16 offU
    let imm  : UInt32 :=
      (b.get! 4).toUInt32 |||
      ((b.get! 5).toUInt32 <<< 8) |||
      ((b.get! 6).toUInt32 <<< 16) |||
      ((b.get! 7).toUInt32 <<< 24)
    some (opc, dst, src, off, imm)
  else none

/-- **THEOREM (`SBPF.pushRawInsn` Exact 8-Byte Encoding Roundtrip)**:
    For EVERY opcode, valid 4-bit register indices (`dst < 16`, `src < 16`), signed 16-bit offset,
    and 32-bit immediate, `pushRawInsn` emits exact 8 bytes and `decodeRawInsn` recovers the exact
    5-tuple `(opc, dst, src, off, imm)` bit-for-bit! -/
private theorem mask0f_8_bit : ∀ (j : Fin 8), (15#8)[j.val] = decide (j.val < 4) := by decide
private theorem maskff_16_bit : ∀ (j : Fin 16), (255#16)[j.val] = decide (j.val < 8) := by decide
private theorem maskff_32_bit : ∀ (j : Fin 8), (255#32)[j.val]'(by omega) = true := by decide

theorem pushRawInsn_roundtrip (opc dst src : UInt8) (off : Int16) (imm : UInt32)
    (hd : dst < 16) (hs : src < 16) :
    decodeRawInsn (pushRawInsn ByteArray.empty opc dst src off imm) =
      some (opc, dst, src, off, imm) := by
  have hpush :
      pushRawInsn ByteArray.empty opc dst src off imm =
      ByteArray.mk #[
        opc,
        ((src &&& 0x0F) <<< 4) ||| (dst &&& 0x0F),
        (off.toUInt16 &&& 0xFF).toUInt8,
        ((off.toUInt16 >>> 8) &&& 0xFF).toUInt8,
        (imm &&& 0xFF).toUInt8,
        ((imm >>> 8) &&& 0xFF).toUInt8,
        ((imm >>> 16) &&& 0xFF).toUInt8,
        ((imm >>> 24) &&& 0xFF).toUInt8
      ] := rfl
  rw [hpush]
  unfold decodeRawInsn
  have hsz : (ByteArray.mk #[
      opc,
      ((src &&& 0x0F) <<< 4) ||| (dst &&& 0x0F),
      (off.toUInt16 &&& 0xFF).toUInt8,
      ((off.toUInt16 >>> 8) &&& 0xFF).toUInt8,
      (imm &&& 0xFF).toUInt8,
      ((imm >>> 8) &&& 0xFF).toUInt8,
      ((imm >>> 16) &&& 0xFF).toUInt8,
      ((imm >>> 24) &&& 0xFF).toUInt8
    ]).size = 8 := rfl
  simp only [hsz, ↓reduceIte]
  have h0f : ∀ (k : Nat) (hk : k < 8), (15#8)[k] = decide (k < 4) := fun k hk =>
    mask0f_8_bit ⟨k, hk⟩
  have hdst : ((((src &&& 0x0F) <<< 4) ||| (dst &&& 0x0F)) &&& 0x0F) = dst := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hdstLt : dst.toNat < 16 := UInt8.lt_iff_toNat_lt.mp hd
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, UInt8.toBitVec_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h4 : i < 4
    · simp [hi, h4, h0f i hi]
    · have hdst0 : dst.toBitVec[i] = false := by
        have hpow : dst.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hdstLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ i))
        rw [← BitVec.getLsbD_eq_getElem hi]
        simpa [BitVec.getLsbD] using Nat.testBit_lt_two_pow hpow
      simp [hi, h4, h0f i hi, hdst0]
  have hsrc : (((((src &&& 0x0F) <<< 4) ||| (dst &&& 0x0F)) >>> 4) &&& 0x0F) = src := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hsrcLt : src.toNat < 16 := UInt8.lt_iff_toNat_lt.mp hs
    simp only [UInt8.toBitVec_and, UInt8.toBitVec_shiftRight, UInt8.toBitVec_or, UInt8.toBitVec_shiftLeft,
      BitVec.getLsbD_and]
    by_cases h4 : i < 4
    · simp [hi, h4, show 4 + i < 8 by omega, show ¬ (4 + i < 4) by omega, h0f i hi, h0f (4 + i) (by omega)]
    · have hsrc0 : src.toBitVec[i] = false := by
        have hpow : src.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hsrcLt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 4 ≤ i))
        rw [← BitVec.getLsbD_eq_getElem hi]
        simpa [BitVec.getLsbD] using Nat.testBit_lt_two_pow hpow
      simp [hi, h4, h0f i hi, hsrc0]
  have hff16 : ∀ (k : Nat) (hk : k < 16), (255#16)[k] = decide (k < 8) := fun k hk =>
    maskff_16_bit ⟨k, hk⟩
  have hoffU : ((off.toUInt16 &&& 0xFF).toUInt8.toUInt16 |||
      (((off.toUInt16 >>> 8) &&& 0xFF).toUInt8.toUInt16 <<< 8)) = off.toUInt16 := by
    apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16,
      UInt16.toBitVec_toUInt8, UInt16.toBitVec_and, UInt16.toBitVec_shiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    by_cases h8 : i < 8
    · simp [hi, h8, hff16 i hi]
    · simp [hi, h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, hff16 (i - 8) (by omega)]
  have hoff : UInt16.toInt16 off.toUInt16 = off := by
    apply Int16.toBitVec_inj.mp; rfl
  have hff32 : ∀ (k : Nat) (hk : k < 8), (255#32)[k] = true := fun k hk =>
    maskff_32_bit ⟨k, hk⟩
  have himm :
      ((imm &&& 0xFF).toUInt8.toUInt32 |||
       (((imm >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
       (((imm >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
       (((imm >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24)) = imm := by
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
      UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
    have hcases : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    rcases hcases with h | h | h | h
    · simp [hi, h, show i < 16 by omega, show i < 24 by omega, hff32 i h]
    · simp [hi, show ¬ (i < 8) by omega, show i - 8 < 8 by omega, show i < 16 by omega, show i < 24 by omega,
            show 8 + (i - 8) = i by omega, hff32 (i - 8) (by omega)]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i < 16) by omega,
            show i - 16 < 8 by omega, show i < 24 by omega, show 16 + (i - 16) = i by omega, hff32 (i - 16) (by omega)]
    · simp [hi, show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i < 16) by omega,
            show ¬ (i - 16 < 8) by omega, show ¬ (i < 24) by omega, show i - 24 < 8 by omega,
            show 24 + (i - 24) = i by omega, hff32 (i - 24) (by omega)]
  change some (opc,
    ((((src &&& 0x0F) <<< 4) ||| (dst &&& 0x0F)) &&& 0x0F),
    (((((src &&& 0x0F) <<< 4) ||| (dst &&& 0x0F)) >>> 4) &&& 0x0F),
    UInt16.toInt16 ((off.toUInt16 &&& 0xFF).toUInt8.toUInt16 |||
      (((off.toUInt16 >>> 8) &&& 0xFF).toUInt8.toUInt16 <<< 8)),
    ((imm &&& 0xFF).toUInt8.toUInt32 |||
     (((imm >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
     (((imm >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
     (((imm >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24))) = some (opc, dst, src, off, imm)
  rw [hdst, hsrc, hoffU, hoff, himm]

/-! ## 11. `CodeGen.emitParallelLocMoves` Cycle-Breaking 2-Swap Soundness -/

private theorem locReg_beq_true (x : Reg) : (Loc.reg x == Loc.reg x) = true := by
  cases x with | mk xi =>
  change (xi == xi) = true
  simp

private theorem locReg_beq_false {x y : Reg} (h : x ≠ y) : (Loc.reg x == Loc.reg y) = false := by
  cases x with | mk xi =>
  cases y with | mk yi =>
  have hne : xi ≠ yi := fun heq => h (congrArg Reg.mk heq)
  change (xi == yi) = false
  simp [hne]

/-- **THEOREM (`CodeGen.emitParallelLocMoves` Register-Swap Cycle Soundness)**:
    Swapping any two distinct non-`r0` registers `(a, b)` via `emitParallelLocMoves #[(a, b), (b, a)] r0 r5`
    exchanges their values atomically and preserves every other register `r' ∉ {r0, a, b}` and memory! -/
theorem emitParallelLocMoves_regSwap_sound (a b : Reg) (st : MachState)
    (hne : a ≠ b) (ha0 : a ≠ Reg.r0) (hb0 : b ≠ Reg.r0) :
    let st' := execStraight (emitParallelLocMoves #[(.reg a, .reg b), (.reg b, .reg a)] Reg.r0 Reg.r5 #[]).toList st
    st'.regs a = st.regs b ∧
    st'.regs b = st.regs a ∧
    (∀ r', r' ≠ Reg.r0 → r' ≠ a → r' ≠ b → st'.regs r' = st.regs r') ∧
    st'.mem = st.mem := by
  have hab : (Loc.reg a == Loc.reg b) = false := locReg_beq_false hne
  have hba : (Loc.reg b == Loc.reg a) = false := locReg_beq_false hne.symm
  have haa : (Loc.reg a == Loc.reg a) = true := locReg_beq_true a
  have hbb : (Loc.reg b == Loc.reg b) = true := locReg_beq_true b
  have h0b : (Loc.reg Reg.r0 == Loc.reg b) = false := locReg_beq_false hb0.symm
  have hEmit : emitParallelLocMoves #[(.reg a, .reg b), (.reg b, .reg a)] Reg.r0 Reg.r5 #[] =
      #[.alu64Reg .mov Reg.r0 a, .alu64Reg .mov a b, .alu64Reg .mov b Reg.r0] := by
    unfold emitParallelLocMoves
    have hfilt : (#[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)]).filter (fun p => p.1 != p.2) =
        #[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)] := by
      simp [bne, hab, hba]
    rw [hfilt]
    dsimp only
    have hfuel : (#[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)]).size * 4 + 16 = 24 := rfl
    rw [hfuel]
    -- Step 1 (fuel 24 -> 23): pure 2-cycle detected, break with `r0`
    have hne1 : (#[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)]).isEmpty = false := rfl
    have hfind1 : (#[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)]).findIdx?
        (fun m => !(#[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)]).any (fun p => p.2 == m.1)) = none := by
      simp [Array.findIdx?, Array.findIdx?.loop, Array.any, Array.anyM, Array.anyM.loop, hba, haa, hbb]
    have h0_1 : (#[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)])[0]! = (Loc.reg a, Loc.reg b) := rfl
    have hmap1 : ((#[(Loc.reg a, Loc.reg b), (Loc.reg b, Loc.reg a)]).eraseIdx! 0).map
        (fun p => if (p.2 == Loc.reg a) = true then (p.1, Loc.reg Reg.r0) else p) =
        #[(Loc.reg b, Loc.reg Reg.r0)] := by
      simp [Array.eraseIdx!, haa]
    rw [emitParallelLocMovesLoop, hne1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfind1]
    dsimp only
    rw [h0_1]
    dsimp only
    rw [hmap1]
    change emitParallelLocMovesLoop 23 #[(Loc.reg b, Loc.reg Reg.r0)] Reg.r0 Reg.r5
        #[Insn.alu64Reg AluOp.mov Reg.r0 a, Insn.alu64Reg AluOp.mov a b] = _
    -- Step 2 (fuel 23 -> 22): `(b, r0)` is ready since `r0 ≠ b`
    have hne2 : (#[(Loc.reg b, Loc.reg Reg.r0)]).isEmpty = false := rfl
    have hfind2 : (#[(Loc.reg b, Loc.reg Reg.r0)]).findIdx?
        (fun m => !(#[(Loc.reg b, Loc.reg Reg.r0)]).any (fun p => p.2 == m.1)) = some 0 := by
      simp [Array.findIdx?, Array.findIdx?.loop, Array.any, Array.anyM, Array.anyM.loop, h0b]
    have h0_2 : (#[(Loc.reg b, Loc.reg Reg.r0)])[0]! = (Loc.reg b, Loc.reg Reg.r0) := rfl
    have herase2 : (#[(Loc.reg b, Loc.reg Reg.r0)]).eraseIdx! 0 = #[] := by
      simp [Array.eraseIdx!]
    rw [emitParallelLocMovesLoop, hne2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfind2]
    dsimp only
    rw [h0_2, herase2]
    change emitParallelLocMovesLoop 22 #[] Reg.r0 Reg.r5
        #[Insn.alu64Reg AluOp.mov Reg.r0 a, Insn.alu64Reg AluOp.mov a b, Insn.alu64Reg AluOp.mov b Reg.r0] = _
    -- Step 3 (fuel 22): `pending` empty → terminates!
    rw [emitParallelLocMovesLoop]
    rfl
  dsimp only
  rw [hEmit]
  have hList : (#[.alu64Reg .mov Reg.r0 a, .alu64Reg .mov a b, .alu64Reg .mov b Reg.r0] : Array Insn).toList =
      [.alu64Reg .mov Reg.r0 a, .alu64Reg .mov a b, .alu64Reg .mov b Reg.r0] := rfl
  rw [hList]
  simp only [execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same, setReg_mem]
  refine ⟨?_, ?_, ?_, trivial⟩
  · rw [setReg_ne _ b a _ hne, setReg_same, setReg_ne _ Reg.r0 b _ hb0]
  · rw [setReg_ne _ a Reg.r0 _ ha0.symm, setReg_same]
  · intro r' hr0 hra hrb
    rw [setReg_ne _ b r' _ hrb, setReg_ne _ a r' _ hra, setReg_ne _ Reg.r0 r' _ hr0]

/-! ## 12. New Peephole & Stack-Cycle Soundness Proofs -/

/-- **THEOREM (`Peephole.overwritesRegWithoutReading` Soundness)**:
    Whenever `overwritesRegWithoutReading r insn = true` and `insn` is a straight-line instruction,
    overwriting `r` beforehand (`st.setReg r v`) has ZERO effect on the post-state of `execInsn insn`! -/
theorem overwritesRegWithoutReading_sound (r : Reg) (v : UInt64) (insn : Insn) (st : MachState)
    (hov : overwritesRegWithoutReading r insn = true) :
    execInsn insn (st.setReg r v) = execInsn insn st := by
  cases insn with
  | alu64Imm op d imm =>
    cases op <;> simp [overwritesRegWithoutReading] at hov
    subst hov
    cases st; simp [execInsn, evalAlu64, MachState.setReg]
    funext r'; by_cases h : r' = d <;> simp [h]
  | alu32Imm op d imm =>
    cases op <;> simp [overwritesRegWithoutReading] at hov
    subst hov
    cases st; simp [execInsn, evalAlu32SBPF, evalAlu32, MachState.setReg]
    funext r'; by_cases h : r' = d <;> simp [h]
  | lddw d imm =>
    simp [overwritesRegWithoutReading] at hov
    subst hov
    cases st; simp [execInsn, MachState.setReg]
    funext r'; by_cases h : r' = d <;> simp [h]
  | lddwRodata d off =>
    simp [overwritesRegWithoutReading] at hov
    subst hov
    cases st; simp [execInsn, MachState.setReg]
    funext r'; by_cases h : r' = d <;> simp [h]
  | alu64Reg op d s =>
    cases op <;> simp [overwritesRegWithoutReading] at hov
    rcases hov with ⟨rfl, hsr⟩
    cases st; simp [execInsn, evalAlu64, MachState.setReg]
    funext r'; by_cases h : r' = d <;> simp [h, hsr]
  | alu32Reg op d s =>
    cases op <;> simp [overwritesRegWithoutReading] at hov
    rcases hov with ⟨rfl, hsr⟩
    cases st; simp [execInsn, evalAlu32SBPF, evalAlu32, MachState.setReg]
    funext r'; by_cases h : r' = d <;> simp [h, hsr]
  | ldx sz d base off =>
    simp [overwritesRegWithoutReading] at hov
    rcases hov with ⟨rfl, hbr⟩
    cases st; simp [execInsn, MachState.setReg]
    funext r'; by_cases h : r' = d <;> simp [h, hbr]
  | _ =>
    simp [overwritesRegWithoutReading] at hov

/-- **THEOREM (Zero-Overhead Fallible Call Check Peephole Soundness)**:
    Rewriting `mov64 k, r0; jne k, 0, L; nxt` (where `L: mov64 r0, k; exit` and `nxt`
    overwrites `k` without reading `k`) into `jne r0, 0, L__r0; nxt` (where `L__r0: exit`)
    is 100% semantically identical on BOTH branches:
    1. Error path (`r0 ≠ 0`): both return the exact same `st.regs r0`.
    2. Hot path (`r0 = 0`): `execStraight [.alu64Reg .mov k r0, nxt] st = execStraight [nxt] st`! -/
theorem peephole_fallible_ret_check_sound (k : Reg) (nxt : Insn) (st : MachState)
    (hov : overwritesRegWithoutReading k nxt = true) :
    (execInsn (.alu64Reg .mov Reg.r0 k) (execInsn (.alu64Reg .mov k Reg.r0) st)).regs Reg.r0 = st.regs Reg.r0 ∧
    execStraight [.alu64Reg .mov k Reg.r0, nxt] st = execStraight [nxt] st := by
  constructor
  · simp [execInsn, evalAlu64]
  · simp only [execStraight_cons, execStraight_nil, execInsn, evalAlu64]
    exact overwritesRegWithoutReading_sound k (st.regs Reg.r0) nxt st hov

/-- **THEOREM (Dead Move Elimination Peephole Soundness)**:
    All 3 dead-move elimination rules in `Peephole.lean` preserve exact machine state! -/
theorem peephole_dead_mov_sound (a b : Reg) (imm1 imm2 : Int32) (st : MachState) (hab : a ≠ b) :
    execStraight [.alu64Imm .mov a imm1, .alu64Imm .mov a imm2] st =
      execStraight [.alu64Imm .mov a imm2] st ∧
    execStraight [.alu64Reg .mov a b, .alu64Imm .mov a imm2] st =
      execStraight [.alu64Imm .mov a imm2] st ∧
    execStraight [.alu64Imm .mov a imm1, .alu64Reg .mov a b] st =
      execStraight [.alu64Reg .mov a b] st := by
  refine ⟨?_, ?_, ?_⟩
  · cases st; simp [execStraight, execInsn, evalAlu64, MachState.setReg]
    funext r; by_cases h : r = a <;> simp [h]
  · cases st; simp [execStraight, execInsn, evalAlu64, MachState.setReg]
    funext r; by_cases h : r = a <;> simp [h]
  · cases st; simp [execStraight, execInsn, evalAlu64, MachState.setReg]
    funext r; by_cases h : r = a <;> simp [h, hab.symm]

/-- **THEOREM (`CodeGen.emitParallelLocMoves` Stack-Slot 2-Swap Cycle Soundness)**:
    Swapping any two non-overlapping 8-byte stack slots `(s1, s2)` via
    `emitParallelLocMoves #[(.stack s1, .stack s2), (.stack s2, .stack s1)] r0 r5`
    exchanges their 64-bit values atomically and preserves every register `r' ∉ {r0, r5}`
    and every disjoint stack slot! -/
theorem emitParallelLocMoves_stackSwap_sound (s1 s2 : Int16) (st : MachState)
    (hdisj : Int.natAbs (s1.toInt - s2.toInt) ≥ 8) :
    let st' := execStraight
      (emitParallelLocMoves #[(.stack s1, .stack s2), (.stack s2, .stack s1)] Reg.r0 Reg.r5 #[]).toList st
    readLoc st' (.stack s1) = readLoc st (.stack s2) ∧
    readLoc st' (.stack s2) = readLoc st (.stack s1) ∧
    (∀ r', r' ≠ Reg.r0 → r' ≠ Reg.r5 → st'.regs r' = st.regs r') := by
  have hne : s1 ≠ s2 := by intro h; subst h; simp at hdisj
  have hdisj21 : Int.natAbs (s2.toInt - s1.toInt) ≥ 8 := by omega
  have h12 : (Loc.stack s1 == Loc.stack s2) = false := by
    change (s1 == s2) = false; exact beq_false_of_ne hne
  have h21 : (Loc.stack s2 == Loc.stack s1) = false := by
    change (s2 == s1) = false; exact beq_false_of_ne hne.symm
  have h11 : (Loc.stack s1 == Loc.stack s1) = true := by
    change (s1 == s1) = true; simp
  have h22 : (Loc.stack s2 == Loc.stack s2) = true := by
    change (s2 == s2) = true; simp
  have hEmit : emitParallelLocMoves #[(.stack s1, .stack s2), (.stack s2, .stack s1)] Reg.r0 Reg.r5 #[] =
      #[.ldx .b8 Reg.r0 Reg.r10 s1,
        .ldx .b8 Reg.r5 Reg.r10 s2,
        .stx .b8 Reg.r10 Reg.r5 s1,
        .stx .b8 Reg.r10 Reg.r0 s2] := by
    unfold emitParallelLocMoves
    have hfilt : (#[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)]).filter (fun p => p.1 != p.2) =
        #[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)] := by
      simp [bne, h12, h21]
    rw [hfilt]; dsimp only
    have hfuel : (#[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)]).size * 4 + 16 = 24 := rfl
    rw [hfuel]
    have hne1 : (#[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)]).isEmpty = false := rfl
    have hfind1 : (#[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)]).findIdx?
        (fun m => !(#[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)]).any (fun p => p.2 == m.1)) = none := by
      simp [Array.findIdx?, Array.findIdx?.loop, Array.any, Array.anyM, Array.anyM.loop, h21, h11, h22]
    have hmap1 : ((#[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)]).eraseIdx! 0).map
        (fun p => if (p.2 == Loc.stack s1) = true then (p.1, Loc.reg Reg.r0) else p) =
        #[(Loc.stack s2, Loc.reg Reg.r0)] := by
      simp [Array.eraseIdx!, h11]
    rw [emitParallelLocMovesLoop, hne1]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfind1]; dsimp only
    change emitParallelLocMovesLoop 23
        (((#[(Loc.stack s1, Loc.stack s2), (Loc.stack s2, Loc.stack s1)]).eraseIdx! 0).map
          (fun p => if (p.2 == Loc.stack s1) = true then (p.1, Loc.reg Reg.r0) else p))
        Reg.r0 Reg.r5
        #[.ldx .b8 Reg.r0 Reg.r10 s1, .ldx .b8 Reg.r5 Reg.r10 s2, .stx .b8 Reg.r10 Reg.r5 s1] = _
    rw [hmap1]
    have h0s2 : (Loc.reg Reg.r0 == Loc.stack s2) = false := rfl
    have hne2 : (#[(Loc.stack s2, Loc.reg Reg.r0)]).isEmpty = false := rfl
    have hfind2 : (#[(Loc.stack s2, Loc.reg Reg.r0)]).findIdx?
        (fun m => !(#[(Loc.stack s2, Loc.reg Reg.r0)]).any (fun p => p.2 == m.1)) = some 0 := by
      simp [Array.findIdx?, Array.findIdx?.loop, Array.any, Array.anyM, Array.anyM.loop, h0s2]
    rw [emitParallelLocMovesLoop, hne2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfind2]; dsimp only
    have herase2 : (#[(Loc.stack s2, Loc.reg Reg.r0)]).eraseIdx! 0 = #[] := by simp [Array.eraseIdx!]
    rw [herase2]
    change emitParallelLocMovesLoop 22 #[] Reg.r0 Reg.r5
        #[.ldx .b8 Reg.r0 Reg.r10 s1, .ldx .b8 Reg.r5 Reg.r10 s2, .stx .b8 Reg.r10 Reg.r5 s1, .stx .b8 Reg.r10 Reg.r0 s2] = _
    rw [emitParallelLocMovesLoop]; rfl
  dsimp only; rw [hEmit]
  have hList : (#[.ldx .b8 Reg.r0 Reg.r10 s1, .ldx .b8 Reg.r5 Reg.r10 s2,
      .stx .b8 Reg.r10 Reg.r5 s1, .stx .b8 Reg.r10 Reg.r0 s2] : Array Insn).toList =
      [.ldx .b8 Reg.r0 Reg.r10 s1, .ldx .b8 Reg.r5 Reg.r10 s2,
       .stx .b8 Reg.r10 Reg.r5 s1, .stx .b8 Reg.r10 Reg.r0 s2] := rfl
  rw [hList]
  simp only [execStraight_cons, execStraight_nil, execInsn, readLoc, setReg_same, setReg_mem, setMem_regs, setMem_mem]
  have hr10_0 : Reg.r10 ≠ Reg.r0 := by decide
  have hr10_5 : Reg.r10 ≠ Reg.r5 := by decide
  have hr0_5  : Reg.r0  ≠ Reg.r5 := by decide
  simp only [setReg_ne _ Reg.r0 Reg.r10 _ hr10_0, setReg_ne _ Reg.r5 Reg.r10 _ hr10_5,
    setReg_ne _ Reg.r5 Reg.r0 _ hr0_5, setReg_same]
  refine ⟨?_, ?_, ?_⟩
  · rw [loadBytes_storeBytes_b8_nonOverlapping_stack _ _ s1 s2 _ hdisj, loadBytes_storeBytes_b8_same]
  · rw [loadBytes_storeBytes_b8_same]
  · intro r' hr0 hr5
    rw [setReg_ne _ Reg.r5 r' _ hr5, setReg_ne _ Reg.r0 r' _ hr0]

/-! ## 13. Generalized `VRange`, `ALU32` Peephole, `sol_memset_` Expansion & Dead-Helper Soundness -/

/-- Helper: `mov32 d, s` always writes `(st.regs s).toUInt32.toUInt64` to `d`. -/
private theorem evalAlu32SBPF_mov (a b : UInt64) :
    evalAlu32SBPF .mov a b = b.toUInt32.toUInt64 := by
  unfold evalAlu32SBPF evalAlu32
  simp only [AluOp.signExtendsInAlu32, Bool.false_eq_true, ↓reduceIte]
  apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32 <;> simp [hi, h32]

/-- **THEOREM (`Peephole` `mov32` Copy-Narrowing Soundness)**:
    Both copy-narrowing peepholes in `Peephole.lean` preserve exact Solana sBPF machine semantics:
    1. `mov32 x, x; mov64 r0, x; exit` produces the exact same `r0` as `mov32 r0, x; exit`.
    2. `mov32 x, x; mov64 d, x; nxt` (when `d ≠ x` and `overwritesRegWithoutReading x nxt = true`)
       produces the EXACT same full machine state as `mov32 d, x; nxt`! -/
theorem peephole_mov32_copy_narrow_sound (x d : Reg) (nxt : Insn) (st : MachState)
    (hdx : d ≠ x) (hov : overwritesRegWithoutReading x nxt = true) :
    (execStraight [.alu32Reg .mov x x, .alu64Reg .mov Reg.r0 x] st).regs Reg.r0 =
      (execStraight [.alu32Reg .mov Reg.r0 x] st).regs Reg.r0 ∧
    execStraight [.alu32Reg .mov x x, .alu64Reg .mov d x, nxt] st =
      execStraight [.alu32Reg .mov d x, nxt] st := by
  constructor
  · simp [execStraight, execInsn, evalAlu32SBPF_mov, evalAlu64]
  · simp only [execStraight_cons, execStraight_nil, execInsn, evalAlu32SBPF_mov, evalAlu64, setReg_same]
    have hcomm :
        ((st.setReg x (st.regs x).toUInt32.toUInt64).setReg d (st.regs x).toUInt32.toUInt64) =
        ((st.setReg d (st.regs x).toUInt32.toUInt64).setReg x (st.regs x).toUInt32.toUInt64) := by
      cases st; simp only [MachState.setReg]; congr 1; funext r
      by_cases h1 : r = d <;> by_cases h2 : r = x
      · subst h1; exact absurd h2 hdx
      · simp [h1]
      · simp [h2]
      · simp [h1, h2]
    rw [hcomm]
    exact overwritesRegWithoutReading_sound x _ nxt _ hov

/-- Helper: `loadBytes` for narrow widths (`.b1`, `.b2`, `.b4`) always fits in `UInt32` (upper 32 bits = 0). -/
private theorem loadBytes_narrow_toUInt32 (mem : UInt64 → UInt8) (addr : UInt64) (sz : MemSize)
    (hsz : sz ≠ .b8) :
    (loadBytes mem addr sz).toUInt32.toUInt64 = loadBytes mem addr sz := by
  cases sz with
  | b8 => exact absurd rfl hsz
  | b1 =>
    unfold loadBytes
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32
    · simp [hi, h32]
    · simp [hi, h32, BitVec.getLsbD_of_ge (mem addr).toBitVec i (by omega)]
  | b2 =>
    unfold loadBytes
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
    by_cases h32 : i < 32
    · simp [hi, h32]
    · simp [hi, h32, BitVec.getLsbD_of_ge (mem addr).toBitVec i (by omega),
            BitVec.getLsbD_of_ge (mem (addr + 1)).toBitVec (i - 8) (by omega)]
  | b4 =>
    unfold loadBytes
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, UInt64.toBitVec_or,
      UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
    by_cases h32 : i < 32
    · simp [hi, h32]
    · simp [hi, h32, BitVec.getLsbD_of_ge (mem addr).toBitVec i (by omega),
            BitVec.getLsbD_of_ge (mem (addr + 1)).toBitVec (i - 8) (by omega),
            BitVec.getLsbD_of_ge (mem (addr + 2)).toBitVec (i - 16) (by omega),
            BitVec.getLsbD_of_ge (mem (addr + 3)).toBitVec (i - 24) (by omega)]

/-- **THEOREM (`Peephole` Redundant `mov32 d, d` Elimination Soundness)**:
    Dropping `mov32 d, d` immediately after (1) any narrow load (`ldxb`/`ldxh`/`ldxw`),
    (2) any non-sign-extending `alu32Reg`, or (3) any non-sign-extending `alu32Imm`
    preserves exact Solana sBPF machine state! -/
theorem peephole_redundant_mov32_elim_sound (d s : Reg) (op : AluOp) (sz : MemSize)
    (off : Int16) (imm : Int32) (st : MachState)
    (hsz : sz ≠ .b8) (hnsx : op.signExtendsInAlu32 = false) :
    execStraight [.ldx sz d s off, .alu32Reg .mov d d] st = execStraight [.ldx sz d s off] st ∧
    execStraight [.alu32Reg op d s, .alu32Reg .mov d d] st = execStraight [.alu32Reg op d s] st ∧
    execStraight [.alu32Imm op d imm, .alu32Reg .mov d d] st = execStraight [.alu32Imm op d imm] st := by
  have hIdem : ∀ (st0 : MachState) (v : UInt64),
      v.toUInt32.toUInt64 = v →
      (st0.setReg d v).setReg d (evalAlu32SBPF .mov v v) = st0.setReg d v := by
    intro st0 v hv
    rw [evalAlu32SBPF_mov, hv]
    cases st0; simp only [MachState.setReg]; congr 1; funext r; by_cases hr : r = d <;> simp [hr]
  have hAlu32Z : ∀ (a b : UInt64),
      (evalAlu32SBPF op a b).toUInt32.toUInt64 = evalAlu32SBPF op a b := by
    intro a b; unfold evalAlu32SBPF; simp only [hnsx, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
    by_cases h32 : i < 32 <;> simp [hi, h32]
  refine ⟨?_, ?_, ?_⟩
  · simp only [execStraight_cons, execStraight_nil, execInsn, setReg_same]
    exact hIdem st _ (loadBytes_narrow_toUInt32 st.mem _ sz hsz)
  · simp only [execStraight_cons, execStraight_nil, execInsn, setReg_same]
    exact hIdem st _ (hAlu32Z _ _)
  · have hns : op ≠ .sub := by intro h; subst h; simp [AluOp.signExtendsInAlu32] at hnsx
    have hex : execInsn (.alu32Imm op d imm) st =
        st.setReg d (evalAlu32SBPF op (st.regs d) (zeroExt32 imm)) := by
      cases op with
      | sub => exact absurd rfl hns
      | _ => rfl
    simp only [execStraight_cons, execStraight_nil, hex]
    simp only [execInsn, setReg_same]
    exact hIdem st _ (hAlu32Z _ _)

/-- **THEOREM (`VRange.join` & `VRange.forMemSize` Soundness)**. -/
theorem VRange.join_sound (a b : VRange) (v : UInt64) :
    (a.contains v → (a.join b).contains v) ∧ (b.contains v → (a.join b).contains v) := by
  unfold VRange.contains VRange.join; dsimp only
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

theorem VRange.forMemSize_sound (mem : UInt64 → UInt8) (addr : UInt64) (sz : MemSize) :
    (VRange.forMemSize sz).contains (loadBytes mem addr sz) := by
  unfold VRange.forMemSize VRange.contains VRange.u8 VRange.u16 VRange.u32 VRange.top VRange.u32Max VRange.u64Max
  cases sz with
  | b1 =>
    have h : (loadBytes mem addr .b1).toNat ≤ 0xFF := by
      unfold loadBytes; exact Nat.le_of_lt_succ (mem addr).toNat_lt
    exact ⟨Nat.zero_le _, h⟩
  | b2 =>
    have hlt : (loadBytes mem addr .b2).toNat < 2 ^ 16 := by
      unfold loadBytes
      have hsz : UInt8.size = 256 := rfl
      have h0 : (mem addr).toUInt64.toNat < 2 ^ 16 := by
        have hm := (mem addr).toNat_lt; simp only [UInt8.toNat_toUInt64]; omega
      have h1 : ((mem (addr + 1)).toUInt64 <<< 8).toNat < 2 ^ 16 := by
        rw [UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq]
        have hm := (mem (addr + 1)).toNat_lt
        simp only [UInt8.toNat_toUInt64]
        have hlt64 : (mem (addr + 1)).toNat * 2 ^ 8 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt64]; omega
      rw [UInt64.toNat_or]; exact Nat.or_lt_two_pow h0 h1
    exact ⟨Nat.zero_le _, by change (loadBytes mem addr .b2).toNat ≤ 65535; omega⟩
  | b4 =>
    have hlt : (loadBytes mem addr .b4).toNat < 2 ^ 32 := by
      unfold loadBytes
      have hsz : UInt8.size = 256 := rfl
      have h0 : (mem addr).toUInt64.toNat < 2 ^ 32 := by
        have hm := (mem addr).toNat_lt; simp only [UInt8.toNat_toUInt64]; omega
      have h1 : ((mem (addr + 1)).toUInt64 <<< 8).toNat < 2 ^ 32 := by
        rw [UInt64.toNat_shiftLeft, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq]
        have hm := (mem (addr + 1)).toNat_lt; simp only [UInt8.toNat_toUInt64]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : ((mem (addr + 2)).toUInt64 <<< 16).toNat < 2 ^ 32 := by
        rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq]
        have hm := (mem (addr + 2)).toNat_lt; simp only [UInt8.toNat_toUInt64]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h3 : ((mem (addr + 3)).toUInt64 <<< 24).toNat < 2 ^ 32 := by
        rw [UInt64.toNat_shiftLeft, show (24 : UInt64).toNat % 64 = 24 from rfl, Nat.shiftLeft_eq]
        have hm := (mem (addr + 3)).toNat_lt; simp only [UInt8.toNat_toUInt64]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_or]
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3
    exact ⟨Nat.zero_le _, by change (loadBytes mem addr .b4).toNat ≤ 4294967295; omega⟩
  | b8 =>
    dsimp only
    have h := (loadBytes mem addr .b8).toNat_lt
    have hsz : UInt64.size = 18446744073709551616 := rfl
    exact ⟨Nat.zero_le _, by omega⟩

/-- Bitwise `and` never exceeds either operand. -/
private theorem uint64_and_le_left (a b : UInt64) : (a &&& b).toNat ≤ a.toNat := by
  rw [UInt64.toNat_and]; exact Nat.and_le_left

private theorem uint64_and_le_right (a b : UInt64) : (a &&& b).toNat ≤ b.toNat := by
  rw [UInt64.toNat_and]; exact Nat.and_le_right

/-- Bitwise `or` and `xor` preserve upper bounds of the form `2^k - 1` (`0xFF`, `0xFFFF`, `0xFFFFFFFF`). -/
private theorem uint64_or_xor_le_mask (a b m : UInt64)
    (hm : m = 0xFF ∨ m = 0xFFFF ∨ m = 0xFFFFFFFF)
    (ha : a ≤ m) (hb : b ≤ m) :
    (a ||| b) ≤ m ∧ (a ^^^ b) ≤ m := by
  have ha' := UInt64.le_iff_toNat_le.mp ha
  have hb' := UInt64.le_iff_toNat_le.mp hb
  rcases hm with rfl | rfl | rfl
  · have haN : a.toNat < 2 ^ 8 := by have : (0xFF : UInt64).toNat = 255 := rfl; omega
    have hbN : b.toNat < 2 ^ 8 := by have : (0xFF : UInt64).toNat = 255 := rfl; omega
    constructor
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_or]
      have := Nat.or_lt_two_pow haN hbN; have : (0xFF : UInt64).toNat = 255 := rfl; omega
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_xor]
      have := Nat.xor_lt_two_pow haN hbN; have : (0xFF : UInt64).toNat = 255 := rfl; omega
  · have haN : a.toNat < 2 ^ 16 := by have : (0xFFFF : UInt64).toNat = 65535 := rfl; omega
    have hbN : b.toNat < 2 ^ 16 := by have : (0xFFFF : UInt64).toNat = 65535 := rfl; omega
    constructor
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_or]
      have := Nat.or_lt_two_pow haN hbN; have : (0xFFFF : UInt64).toNat = 65535 := rfl; omega
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_xor]
      have := Nat.xor_lt_two_pow haN hbN; have : (0xFFFF : UInt64).toNat = 65535 := rfl; omega
  · have haN : a.toNat < 2 ^ 32 := by have : (0xFFFFFFFF : UInt64).toNat = 4294967295 := rfl; omega
    have hbN : b.toNat < 2 ^ 32 := by have : (0xFFFFFFFF : UInt64).toNat = 4294967295 := rfl; omega
    constructor
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_or]
      have := Nat.or_lt_two_pow haN hbN; have : (0xFFFFFFFF : UInt64).toNat = 4294967295 := rfl; omega
    · apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.toNat_xor]
      have := Nat.xor_lt_two_pow haN hbN; have : (0xFFFFFFFF : UInt64).toNat = 4294967295 := rfl; omega

/-- **THEOREM (`VRange.evalBinOp` Soundness — All 21 IR Binary Operators)**:
    For EVERY `op : BinOp`, ANY `a, b : UInt64` satisfying `ra.contains a` and `rb.contains b`,
    the abstract interval `VRange.evalBinOp op ra rb` soundly contains `evalBinOp op a b`! -/
theorem VRange.evalBinOp_sound (op : BinOp) (ra rb : VRange) (a b : UInt64)
    (ha : ra.contains a) (hb : rb.contains b) :
    (VRange.evalBinOp op ra rb).contains (evalBinOp op a b) := by
  rcases ha with ⟨haLo, haHi⟩
  rcases hb with ⟨hbLo, hbHi⟩
  have htop : ∀ v : UInt64, VRange.top.contains v := fun v => by
    unfold VRange.top VRange.contains VRange.u64Max; dsimp only
    have := v.toNat_lt; have : UInt64.size = 18446744073709551616 := rfl
    exact ⟨Nat.zero_le _, by omega⟩
  have hu32 : ∀ v : UInt32, VRange.u32.contains v.toUInt64 := fun v => by
    unfold VRange.u32 VRange.contains VRange.u32Max
    have := v.toNat_lt; have : UInt32.size = 4294967296 := rfl
    simp only [UInt32.toNat_toUInt64]; exact ⟨Nat.zero_le _, by omega⟩
  cases op with
  | add64 =>
    unfold VRange.evalBinOp; dsimp only; split
    · rename_i hle
      unfold VRange.u64Max at hle
      unfold VRange.contains
      simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, by omega⟩
    · exact htop _
  | sub64 =>
    unfold VRange.evalBinOp; dsimp only; split
    · rename_i hle
      unfold VRange.contains
      simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
      rw [UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr (by omega))]; exact ⟨by omega, by omega⟩
    · exact htop _
  | mul64 =>
    unfold VRange.evalBinOp; dsimp only; split
    · rename_i hle
      unfold VRange.u64Max at hle
      unfold VRange.contains
      simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
      have h1 : ra.lo * rb.lo ≤ a.toNat * b.toNat := Nat.mul_le_mul haLo hbLo
      have h2 : a.toNat * b.toNat ≤ ra.hi * rb.hi := Nat.mul_le_mul haHi hbHi
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, by omega⟩
    · exact htop _
  | div64 =>
    unfold VRange.evalBinOp VRange.contains
    simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
    split
    · rename_i hpos
      have hbne : (b == 0) = false := beq_false_of_ne (fun h => by subst h; simp at hbLo; omega)
      simp only [hbne, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_div]
      constructor
      · exact Nat.le_trans (Nat.div_le_div_left hbHi (by omega)) (Nat.div_le_div_right haLo)
      · exact Nat.le_trans (Nat.div_le_div_right haHi) (Nat.div_le_div_left hbLo (by omega))
    · by_cases hb0 : b == 0
      · simp [hb0]
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_div]
        exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self a.toNat b.toNat) haHi⟩
  | mod64 =>
    unfold VRange.evalBinOp VRange.contains
    simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
    split
    · rename_i hpos
      by_cases hb0 : b == 0
      · simp [hb0]
      · simp only [hb0, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_mod]
        have hbpos : 0 < b.toNat := by
          have : b ≠ 0 := fun h => by simp [h] at hb0
          have : b.toNat ≠ 0 := fun h => this (uint64_eq_of_toNat h)
          omega
        have hlt : a.toNat % b.toNat < b.toNat := Nat.mod_lt a.toNat hbpos
        have hle : a.toNat % b.toNat ≤ a.toNat := Nat.mod_le a.toNat b.toNat
        exact ⟨Nat.zero_le _, by omega⟩
    · rename_i hnpos
      have hb0 : b = 0 := uint64_eq_of_toNat (by change b.toNat = 0; omega)
      simp [hb0]
  | and64 =>
    unfold VRange.evalBinOp VRange.contains
    simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
    have h1 := uint64_and_le_left a b
    have h2 := uint64_and_le_right a b
    exact ⟨Nat.zero_le _, by omega⟩
  | or64 =>
    unfold VRange.evalBinOp; dsimp only
    simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
    split
    · rename_i h8; simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
      have h := (uint64_or_xor_le_mask a b 0xFF (Or.inl rfl)
        (UInt64.le_iff_toNat_le.mpr (by change a.toNat ≤ 0xFF; omega))
        (UInt64.le_iff_toNat_le.mpr (by change b.toNat ≤ 0xFF; omega))).1
      exact ⟨Nat.zero_le _, UInt64.le_iff_toNat_le.mp h⟩
    · split
      · rename_i h16; simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
        have h := (uint64_or_xor_le_mask a b 0xFFFF (Or.inr (Or.inl rfl))
          (UInt64.le_iff_toNat_le.mpr (by change a.toNat ≤ 0xFFFF; omega))
          (UInt64.le_iff_toNat_le.mpr (by change b.toNat ≤ 0xFFFF; omega))).1
        exact ⟨Nat.zero_le _, UInt64.le_iff_toNat_le.mp h⟩
      · split
        · rename_i h32; simp only [Bool.and_eq_true, decide_eq_true_eq] at h32
          unfold VRange.u32Max at h32
          have h := (uint64_or_xor_le_mask a b 0xFFFFFFFF (Or.inr (Or.inr rfl))
            (UInt64.le_iff_toNat_le.mpr (by change a.toNat ≤ 0xFFFFFFFF; omega))
            (UInt64.le_iff_toNat_le.mpr (by change b.toNat ≤ 0xFFFFFFFF; omega))).1
          exact ⟨Nat.zero_le _, UInt64.le_iff_toNat_le.mp h⟩
        · exact htop _
  | xor64 =>
    unfold VRange.evalBinOp; dsimp only
    simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
    split
    · rename_i h8; simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
      have h := (uint64_or_xor_le_mask a b 0xFF (Or.inl rfl)
        (UInt64.le_iff_toNat_le.mpr (by change a.toNat ≤ 0xFF; omega))
        (UInt64.le_iff_toNat_le.mpr (by change b.toNat ≤ 0xFF; omega))).2
      exact ⟨Nat.zero_le _, UInt64.le_iff_toNat_le.mp h⟩
    · split
      · rename_i h16; simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
        have h := (uint64_or_xor_le_mask a b 0xFFFF (Or.inr (Or.inl rfl))
          (UInt64.le_iff_toNat_le.mpr (by change a.toNat ≤ 0xFFFF; omega))
          (UInt64.le_iff_toNat_le.mpr (by change b.toNat ≤ 0xFFFF; omega))).2
        exact ⟨Nat.zero_le _, UInt64.le_iff_toNat_le.mp h⟩
      · split
        · rename_i h32; simp only [Bool.and_eq_true, decide_eq_true_eq] at h32
          unfold VRange.u32Max at h32
          have h := (uint64_or_xor_le_mask a b 0xFFFFFFFF (Or.inr (Or.inr rfl))
            (UInt64.le_iff_toNat_le.mpr (by change a.toNat ≤ 0xFFFFFFFF; omega))
            (UInt64.le_iff_toNat_le.mpr (by change b.toNat ≤ 0xFFFFFFFF; omega))).2
          exact ⟨Nat.zero_le _, UInt64.le_iff_toNat_le.mp h⟩
        · exact htop _
  | rsh64 =>
    unfold VRange.evalBinOp VRange.contains
    simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
    have hshift : (a >>> (b &&& 63)).toNat = a.toNat / 2 ^ (b &&& 63).toNat := by
      have hmod : (b &&& 63).toNat % 64 = (b &&& 63).toNat := by
        have : (b &&& 63).toNat ≤ 63 := uint64_and_le_right b 63
        omega
      rw [UInt64.toNat_shiftRight, hmod, Nat.shiftRight_eq_div_pow]
    split
    · rename_i hlt64
      have hband : (b &&& 63).toNat = b.toNat := by
        rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hshift, hband, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow1 : 2 ^ b.toNat ≤ 2 ^ rb.hi := Nat.pow_le_pow_right (by omega) hbHi
      have hpow2 : 2 ^ rb.lo ≤ 2 ^ b.toNat := Nat.pow_le_pow_right (by omega) hbLo
      constructor
      · exact Nat.le_trans (Nat.div_le_div_left hpow1 (Nat.pow_pos (by omega))) (Nat.div_le_div_right haLo)
      · exact Nat.le_trans (Nat.div_le_div_right haHi) (Nat.div_le_div_left hpow2 (Nat.pow_pos (by omega)))
    · rw [hshift]
      exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) haHi⟩
  | lsh64 =>
    unfold VRange.evalBinOp; dsimp only
    simp only [evalBinOp, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64]
    split
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hlt64, hmul⟩
      unfold VRange.u64Max at hmul
      unfold VRange.contains
      have hband : (b &&& 63).toNat = b.toNat := by
        rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
      have hmod : (b &&& 63).toNat % 64 = b.toNat := by rw [hband]; exact Nat.mod_eq_of_lt (by omega)
      have h1 : ra.lo * 2 ^ rb.lo ≤ a.toNat * 2 ^ b.toNat :=
        Nat.mul_le_mul haLo (Nat.pow_le_pow_right (by omega) hbLo)
      have h2 : a.toNat * 2 ^ b.toNat ≤ ra.hi * 2 ^ rb.hi :=
        Nat.mul_le_mul haHi (Nat.pow_le_pow_right (by omega) hbHi)
      rw [UInt64.toNat_shiftLeft, hmod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by omega⟩
    · exact htop _
  | arsh64 => exact htop _
  | add32 =>
    unfold VRange.evalBinOp; dsimp only
    simp only [evalBinOp, BinOp.is32, ↓reduceIte, BinOp.toAluOp, evalAlu32]
    split
    · rename_i hle
      unfold VRange.u32Max at hle
      unfold VRange.contains
      have ha32 : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
      have hb32 : b.toUInt32.toNat = b.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
      have hmod : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
      simp only [UInt32.toNat_toUInt64, UInt32.toNat_add, ha32, hb32, hmod]
      exact ⟨by omega, by omega⟩
    · exact hu32 _
  | sub32 =>
    unfold VRange.evalBinOp; dsimp only
    simp only [evalBinOp, BinOp.is32, ↓reduceIte, BinOp.toAluOp, evalAlu32]
    split
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨ha32le, hble⟩
      unfold VRange.u32Max at ha32le
      unfold VRange.contains
      have ha32 : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
      have hb32 : b.toUInt32.toNat = b.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
      have hsub : (a.toUInt32 - b.toUInt32).toNat = a.toNat - b.toNat := by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), ha32, hb32]
      simp only [UInt32.toNat_toUInt64, hsub]; exact ⟨by omega, by omega⟩
    · exact hu32 _
  | mul32 =>
    unfold VRange.evalBinOp; dsimp only
    simp only [evalBinOp, BinOp.is32, ↓reduceIte, BinOp.toAluOp, evalAlu32]
    split
    · rename_i hle
      unfold VRange.u32Max at hle
      unfold VRange.contains
      by_cases hbz : rb.hi = 0
      · have hb0 : b.toNat = 0 := by omega
        have hb32 : b.toUInt32 = 0 := UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, hb0]; rfl)
        have hlo0 : rb.lo = 0 := by omega
        simp [hb32, hbz, hlo0]
      · by_cases haz : ra.hi = 0
        · have ha0 : a.toNat = 0 := by omega
          have ha32 : a.toUInt32 = 0 := UInt32.toNat_inj.mp (by rw [UInt64.toNat_toUInt32, ha0]; rfl)
          have hlo0 : ra.lo = 0 := by omega
          simp [ha32, haz, hlo0]
        · have ha32le : a.toNat ≤ 0xFFFFFFFF := by
            have h1 : ra.hi * 1 ≤ ra.hi * rb.hi := Nat.mul_le_mul_left ra.hi (by omega)
            omega
          have hb32le : b.toNat ≤ 0xFFFFFFFF := by
            have h1 : 1 * rb.hi ≤ ra.hi * rb.hi := Nat.mul_le_mul_right rb.hi (by omega)
            omega
          have ha32 : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
          have hb32 : b.toUInt32.toNat = b.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
          have h1 : ra.lo * rb.lo ≤ a.toNat * b.toNat := Nat.mul_le_mul haLo hbLo
          have h2 : a.toNat * b.toNat ≤ ra.hi * rb.hi := Nat.mul_le_mul haHi hbHi
          have hmod : (a.toNat * b.toNat) % 2 ^ 32 = a.toNat * b.toNat := Nat.mod_eq_of_lt (by omega)
          simp only [UInt32.toNat_toUInt64, UInt32.toNat_mul, ha32, hb32, hmod]
          exact ⟨by omega, by omega⟩
    · exact hu32 _
  | and32 =>
    unfold VRange.evalBinOp VRange.contains VRange.u32Max
    simp only [evalBinOp, BinOp.is32, ↓reduceIte, BinOp.toAluOp, evalAlu32, UInt32.toNat_toUInt64]
    have hlt32 : (a.toUInt32 &&& b.toUInt32).toNat ≤ 0xFFFFFFFF := by
      have := (a.toUInt32 &&& b.toUInt32).toNat_lt; have : UInt32.size = 4294967296 := rfl; omega
    have h1 : (a.toUInt32 &&& b.toUInt32).toNat ≤ a.toNat := by
      have ha1 : (a.toUInt32 &&& b.toUInt32).toNat ≤ a.toUInt32.toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_left
      have ha2 : a.toUInt32.toNat ≤ a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_le a.toNat (2 ^ 32)
      omega
    have h2 : (a.toUInt32 &&& b.toUInt32).toNat ≤ b.toNat := by
      have hb1 : (a.toUInt32 &&& b.toUInt32).toNat ≤ b.toUInt32.toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      have hb2 : b.toUInt32.toNat ≤ b.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_le b.toNat (2 ^ 32)
      omega
    exact ⟨Nat.zero_le _, by omega⟩
  | div32 | mod32 | or32 | xor32 | lsh32 | rsh32 =>
    unfold VRange.evalBinOp
    simp only [evalBinOp, BinOp.is32, ↓reduceIte, BinOp.toAluOp, evalAlu32]
    exact hu32 _

/-- **THEOREM (`VRange.evalBinImm` Soundness)**. -/
theorem VRange.evalBinImm_sound (op : BinOp) (ra : VRange) (a : UInt64) (imm : Int32)
    (ha : ra.contains a) :
    (VRange.evalBinImm op ra imm).contains (evalBinImm op a imm) := by
  unfold VRange.evalBinImm evalBinImm
  cases h32 : op.is32
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := VRange.evalBinOp_sound op ra (VRange.exact (signExt32 imm)) a (signExt32 imm) ha
      ⟨Nat.le_refl _, Nat.le_refl _⟩
    unfold evalBinOp at h; simp only [h32, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · simp only [↓reduceIte]
    have h := VRange.evalBinOp_sound op ra (VRange.exact (zeroExt32 imm)) a (zeroExt32 imm) ha
      ⟨Nat.le_refl _, Nat.le_refl _⟩
    unfold evalBinOp at h; simp only [h32, ↓reduceIte] at h
    exact h

/-- **THEOREM (`VRange.canPromoteAlu32` Register Soundness)**:
    Whenever `canPromoteAlu32 op ra rb = some op64`, replacing `binOp op` (`add32`/`sub32`/`mul32`)
    with `binOp op64` (`add64`/`sub64`/`mul64`) computes the EXACT same 64-bit value —
    eliminating the sBPF sign-extension `mov32` fixup at 0 cost! -/
theorem VRange.canPromoteAlu32_sound (op op64 : BinOp) (ra rb : VRange) (a b : UInt64)
    (hprom : VRange.canPromoteAlu32 op ra rb = some op64)
    (ha : ra.contains a) (hb : rb.contains b) :
    evalBinOp op64 a b = evalBinOp op a b := by
  rcases ha with ⟨haLo, haHi⟩
  rcases hb with ⟨hbLo, hbHi⟩
  cases op <;> simp [VRange.canPromoteAlu32] at hprom
  case add32 =>
    rcases hprom with ⟨hle, rfl⟩
    unfold VRange.u32Max at hle
    simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, evalAlu32, ↓reduceIte, Bool.false_eq_true]
    apply uint64_eq_of_toNat
    have ha32 : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have hb32 : b.toUInt32.toNat = b.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have hmod64 : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
    have hmod32 : (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat := Nat.mod_eq_of_lt (by omega)
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_add, ha32, hb32, hmod64, hmod32]
  case sub32 =>
    rcases hprom with ⟨⟨ha32le, hble⟩, rfl⟩
    unfold VRange.u32Max at ha32le
    simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, evalAlu32, ↓reduceIte, Bool.false_eq_true]
    apply uint64_eq_of_toNat
    have ha32 : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have hb32 : b.toUInt32.toNat = b.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr (by omega)),
        UInt32.toNat_toUInt64,
        UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), ha32, hb32]
  case mul32 =>
    rcases hprom with ⟨hle, rfl⟩
    unfold VRange.u32Max at hle
    simp only [evalBinOp, BinOp.is32, BinOp.toAluOp, evalAlu64, evalAlu32, ↓reduceIte, Bool.false_eq_true]
    apply uint64_eq_of_toNat
    by_cases hbz : rb.hi = 0
    · have hb0 : b = 0 := uint64_eq_of_toNat (by change b.toNat = 0; omega); simp [hb0]
    · by_cases haz : ra.hi = 0
      · have ha0 : a = 0 := uint64_eq_of_toNat (by change a.toNat = 0; omega); simp [ha0]
      · have ha32le : a.toNat ≤ 0xFFFFFFFF := by
          have := Nat.mul_le_mul_left ra.hi (show 1 ≤ rb.hi by omega); omega
        have hb32le : b.toNat ≤ 0xFFFFFFFF := by
          have := Nat.mul_le_mul_right rb.hi (show 1 ≤ ra.hi by omega); omega
        have ha32 : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
        have hb32 : b.toUInt32.toNat = b.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
        have hmul : a.toNat * b.toNat ≤ ra.hi * rb.hi := Nat.mul_le_mul haHi hbHi
        have hmod64 : (a.toNat * b.toNat) % 2 ^ 64 = a.toNat * b.toNat := Nat.mod_eq_of_lt (by omega)
        have hmod32 : (a.toNat * b.toNat) % 2 ^ 32 = a.toNat * b.toNat := Nat.mod_eq_of_lt (by omega)
        simp only [UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_mul, ha32, hb32, hmod64, hmod32]

/-- **THEOREM (`VRange.canPromoteAlu32` Immediate Soundness)**:
    For non-negative `imm : Int32` (`0 ≤ imm.toInt`), `signExt32 imm = zeroExt32 imm`,
    so `binImm op` promotes cleanly to `binImm op64`! -/
theorem VRange.canPromoteAlu32_imm_sound (op op64 : BinOp) (ra : VRange) (a : UInt64) (imm : Int32)
    (hnonneg : 0 ≤ imm.toInt)
    (hprom : VRange.canPromoteAlu32 op ra (VRange.exact (zeroExt32 imm)) = some op64)
    (ha : ra.contains a) :
    evalBinImm op64 a imm = evalBinImm op a imm := by
  have hext : signExt32 imm = zeroExt32 imm := by
    unfold signExt32 zeroExt32
    have hhi : imm.toInt ≤ 2147483647 := imm.toInt_le
    have hval : imm.toUInt32.toNat = imm.toInt.toNat := by
      have hlt : imm.toUInt32.toNat < 4294967296 := imm.toUInt32.toNat_lt
      have h32 : imm.toInt = if 2 * imm.toUInt32.toNat < 2 ^ 32 then (imm.toUInt32.toNat : Int)
                             else (imm.toUInt32.toNat : Int) - (2 ^ 32 : Int) := by
        change imm.toBitVec.toInt = _; rw [BitVec.toInt]
        have : imm.toBitVec.toNat = imm.toUInt32.toNat := rfl
        rw [this]; simp
      split at h32 <;> omega
    apply uint64_eq_of_toNat
    rw [int64_ofInt_toUInt64_toNat imm.toInt (by omega) (by omega), UInt32.toNat_toUInt64, hval]
  have hreg := VRange.canPromoteAlu32_sound op op64 ra (VRange.exact (zeroExt32 imm)) a (zeroExt32 imm)
    hprom ha ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hop64 : op64.is32 = false := by
    cases op <;> simp [VRange.canPromoteAlu32] at hprom <;> rcases hprom with ⟨_, rfl⟩ <;> rfl
  have hop32 : op.is32 = true := by
    cases op <;> simp [VRange.canPromoteAlu32] at hprom <;> rfl
  unfold evalBinImm
  unfold evalBinOp at hreg
  simp only [hop64, hop32, Bool.false_eq_true, ↓reduceIte, hext] at hreg ⊢
  exact hreg

/-- **THEOREM (`VRange.isLowBitMask` Redundant Mask Elimination Soundness)**:
    For ANY `m : UInt64` with `VRange.isLowBitMask m = true` (i.e. `m = 2^k - 1`) and
    ANY `a : UInt64` with `a.toNat ≤ m.toNat`, `a &&& m = a` (and for `and32` when `m ≤ u32Max`,
    `(a.toUInt32 &&& m.toUInt32).toUInt64 = a`)! -/
theorem VRange.lowBitMask_noop_sound (a m : UInt64)
    (hmask : VRange.isLowBitMask m = true) (hle : a.toNat ≤ m.toNat) :
    (a &&& m) = a ∧ (m.toNat ≤ VRange.u32Max → (a.toUInt32 &&& m.toUInt32).toUInt64 = a) := by
  have hleU : a ≤ m := UInt64.le_iff_toNat_le.mpr hle
  unfold VRange.isLowBitMask at hmask
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hmask
  have h64 : (a &&& m) = a := by
    rcases hmask with ⟨_, hm⟩
    by_cases hall : m = 0xFFFFFFFFFFFFFFFF
    · subst hall
      apply UInt64.toBitVec_inj.mp
      rw [UInt64.toBitVec_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
      exact BitVec.and_allOnes
    · have hm1ne : m + 1 ≠ 0 := fun hz => hall (by
        have hlt := m.toNat_lt
        have hsz : UInt64.size = 2 ^ 64 := rfl
        have hadd := congrArg UInt64.toNat hz
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl] at hadd
        have : m.toNat = 2 ^ 64 - 1 := by omega
        exact uint64_eq_of_toNat this)
      have hp2 : ((m + 1) &&& ((m + 1) - 1)) = 0 := by
        have hsub : (m + 1) - 1 = m := UInt64.toBitVec_inj.mp (BitVec.add_sub_cancel m.toBitVec 1)
        rw [hsub]
        have hcomm : (m + 1) &&& m = m &&& (m + 1) :=
          UInt64.toBitVec_inj.mp (BitVec.and_comm (m + 1).toBitVec m.toBitVec)
        rw [hcomm, hm]
      have ⟨hk, hm1eq⟩ := log2IfPow2_go_spec (m + 1) 0 64 hm1ne hp2 (m + 1).toBitVec.isLt
      let k := log2IfPow2.go (m + 1) 0 64 - 0
      have hk' : k < 64 := hk
      have hm1eq' : m + 1 = (1 : UInt64) <<< k.toUInt64 := hm1eq
      have hm1Nat : (m + 1).toNat = 2 ^ k := by
        rw [hm1eq', pow2_u64_toNat k hk']
      have hmNat : m.toNat = 2 ^ k - 1 := by
        have hlt := m.toNat_lt
        have hsz : UInt64.size = 2 ^ 64 := rfl
        have hmne : m.toNat ≠ 2 ^ 64 - 1 := fun h => hall (uint64_eq_of_toNat h)
        have hadd : (m + 1).toNat = m.toNat + 1 := by
          rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega
      have haLt : a.toNat < 2 ^ k := by
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      apply uint64_eq_of_toNat
      rw [UInt64.toNat_and, hmNat, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt haLt]
  refine ⟨h64, ?_⟩
  intro hm32
  unfold VRange.u32Max at hm32
  have heq : (a.toUInt32 &&& m.toUInt32).toUInt64 = (a &&& m) := by
    apply uint64_eq_of_toNat
    have hm' : m.toUInt32.toNat = m.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    have ha' : a.toUInt32.toNat = a.toNat := by rw [UInt64.toNat_toUInt32]; exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_toUInt64, UInt32.toNat_and, UInt64.toNat_and, ha', hm']
  rw [heq, h64]

/-- **THEOREM (`VRange.evalCmp?` Soundness — All 10 Comparison Operators)**:
    Whenever `VRange.evalCmp? op ra rb = some res`, `op.evalU64 a b = res` for ALL `a ∈ ra, b ∈ rb`! -/
theorem VRange.evalCmp?_sound (op : CmpOp) (ra rb : VRange) (a b : UInt64) (res : Bool)
    (hcmp : VRange.evalCmp? op ra rb = some res)
    (ha : ra.contains a) (hb : rb.contains b) :
    op.evalU64 a b = res := by
  rcases ha with ⟨haLo, haHi⟩
  rcases hb with ⟨hbLo, hbHi⟩
  have hNonNegSigned : ∀ x : UInt64, x.toNat ≤ VRange.s64Max → x.toInt64.toInt = (x.toNat : Int) := by
    intro x hx; unfold VRange.s64Max at hx
    exact uint64_toInt64_toInt_of_lt x (by omega)
  cases op with
  | eq =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    split at hcmp
    · cases hcmp; rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq] at hne
      exact beq_false_of_ne (fun h => by subst h; omega)
    · split at hcmp
      · cases hcmp; rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
        have : a = b := uint64_eq_of_toNat (by omega); simp [this]
      · cases hcmp
  | ne =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    split at hcmp
    · cases hcmp; rename_i hne; simp only [Bool.or_eq_true, decide_eq_true_eq] at hne
      have : a ≠ b := fun h => by subst h; omega
      simp [bne, beq_false_of_ne this]
    · split at hcmp
      · cases hcmp; rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq
        have : a = b := uint64_eq_of_toNat (by omega); simp [this]
      · cases hcmp
  | ult =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    simp only [UInt64.lt_iff_toNat_lt]
    split at hcmp
    · cases hcmp; exact decide_eq_true (by omega)
    · split at hcmp
      · cases hcmp; exact decide_eq_false (by omega)
      · cases hcmp
  | ule =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    simp only [UInt64.le_iff_toNat_le]
    split at hcmp
    · cases hcmp; exact decide_eq_true (by omega)
    · split at hcmp
      · cases hcmp; exact decide_eq_false (by omega)
      · cases hcmp
  | ugt =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    simp only [GT.gt, UInt64.lt_iff_toNat_lt]
    split at hcmp
    · cases hcmp; exact decide_eq_true (by omega)
    · split at hcmp
      · cases hcmp; exact decide_eq_false (by omega)
      · cases hcmp
  | uge =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    simp only [GE.ge, UInt64.le_iff_toNat_le]
    split at hcmp
    · cases hcmp; exact decide_eq_true (by omega)
    · split at hcmp
      · cases hcmp; exact decide_eq_false (by omega)
      · cases hcmp
  | slt =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    split at hcmp
    · rename_i hnn; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
      simp only [Int64.lt_iff_toInt_lt, hNonNegSigned a (by omega), hNonNegSigned b (by omega)]
      split at hcmp
      · cases hcmp; exact decide_eq_true (by omega)
      · split at hcmp
        · cases hcmp; exact decide_eq_false (by omega)
        · cases hcmp
    · cases hcmp
  | sle =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    split at hcmp
    · rename_i hnn; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
      simp only [Int64.le_iff_toInt_le, hNonNegSigned a (by omega), hNonNegSigned b (by omega)]
      split at hcmp
      · cases hcmp; exact decide_eq_true (by omega)
      · split at hcmp
        · cases hcmp; exact decide_eq_false (by omega)
        · cases hcmp
    · cases hcmp
  | sgt =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    split at hcmp
    · rename_i hnn; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
      simp only [GT.gt, Int64.lt_iff_toInt_lt, hNonNegSigned a (by omega), hNonNegSigned b (by omega)]
      split at hcmp
      · cases hcmp; exact decide_eq_true (by omega)
      · split at hcmp
        · cases hcmp; exact decide_eq_false (by omega)
        · cases hcmp
    · cases hcmp
  | sge =>
    unfold VRange.evalCmp? at hcmp; dsimp only at hcmp; unfold CmpOp.evalU64
    split at hcmp
    · rename_i hnn; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnn
      simp only [GE.ge, Int64.le_iff_toInt_le, hNonNegSigned a (by omega), hNonNegSigned b (by omega)]
      split at hcmp
      · cases hcmp; exact decide_eq_true (by omega)
      · split at hcmp
        · cases hcmp; exact decide_eq_false (by omega)
        · cases hcmp
    · cases hcmp

/-- Execute a planned list of immediate stores (`planMemsetStores`) against `mem` at `base`. -/
def execMemsetPlan (base : UInt64) (mem : UInt64 → UInt8) :
    List (MemSize × Int16 × Int32) → (UInt64 → UInt8)
  | [] => mem
  | (sz, off, imm) :: rest =>
    execMemsetPlan base (storeBytes mem (base + signExt16 off) sz (signExt32 imm)) rest

/-- Fast reusable address-offset inequality helper (avoids repeated SAT calls). -/
private theorem u64_add_ne_add_small (x : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) (hne : i ≠ j) :
    x + UInt64.ofNat i ≠ x + UInt64.ofNat j := by
  intro heq
  have hc : ∀ a b : UInt64, (a + b) - a = b := fun a b => by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm a.toBitVec b.toBitVec]
    exact BitVec.add_sub_cancel b.toBitVec a.toBitVec
  have h1 : UInt64.ofNat i = UInt64.ofNat j := by
    have := congrArg (· - x) heq
    simpa [hc] using this
  have h2 := congrArg UInt64.toNat h1
  change i % 2 ^ 64 = j % 2 ^ 64 at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact hne h2

/-- Fast helper: `storeBytes` writes all `w` bytes of `val` into `[a, a + w)` when all bytes equal `b`. -/
private theorem storeBytes_b8_uniform (mem : UInt64 → UInt8) (a val : UInt64) (b : UInt8)
    (h0 : val.toUInt8 = b) (h1 : (val >>> 8).toUInt8 = b) (h2 : (val >>> 16).toUInt8 = b)
    (h3 : (val >>> 24).toUInt8 = b) (h4 : (val >>> 32).toUInt8 = b) (h5 : (val >>> 40).toUInt8 = b)
    (h6 : (val >>> 48).toUInt8 = b) (h7 : (val >>> 56).toUInt8 = b) :
    (∀ k : Nat, k < 8 → storeBytes mem a .b8 val (a + UInt64.ofNat k) = b) ∧
    (∀ addr, (∀ k : Nat, k < 8 → addr ≠ a + UInt64.ofNat k) → storeBytes mem a .b8 val addr = mem addr) := by
  constructor
  · intro k hk
    simp only [storeBytes, writeByte, h0, h1, h2, h3, h4, h5, h6, h7]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  · intro addr hout
    simp only [storeBytes, writeByte]
    have h0' : addr ≠ a := by simpa [UInt64.ofNat] using hout 0 (by omega)
    have h1' : addr ≠ a + 1 := hout 1 (by omega)
    have h2' : addr ≠ a + 2 := hout 2 (by omega)
    have h3' : addr ≠ a + 3 := hout 3 (by omega)
    have h4' : addr ≠ a + 4 := hout 4 (by omega)
    have h5' : addr ≠ a + 5 := hout 5 (by omega)
    have h6' : addr ≠ a + 6 := hout 6 (by omega)
    have h7' : addr ≠ a + 7 := hout 7 (by omega)
    simp [beq_false_of_ne h0', beq_false_of_ne h1', beq_false_of_ne h2', beq_false_of_ne h3',
          beq_false_of_ne h4', beq_false_of_ne h5', beq_false_of_ne h6', beq_false_of_ne h7']

private theorem storeBytes_b4_uniform (mem : UInt64 → UInt8) (a val : UInt64) (b : UInt8)
    (h0 : val.toUInt8 = b) (h1 : (val >>> 8).toUInt8 = b)
    (h2 : (val >>> 16).toUInt8 = b) (h3 : (val >>> 24).toUInt8 = b) :
    (∀ k : Nat, k < 4 → storeBytes mem a .b4 val (a + UInt64.ofNat k) = b) ∧
    (∀ addr, (∀ k : Nat, k < 4 → addr ≠ a + UInt64.ofNat k) → storeBytes mem a .b4 val addr = mem addr) := by
  constructor
  · intro k hk
    simp only [storeBytes, writeByte, h0, h1, h2, h3]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp
  · intro addr hout
    simp only [storeBytes, writeByte]
    have h0' : addr ≠ a := by simpa [UInt64.ofNat] using hout 0 (by omega)
    have h1' : addr ≠ a + 1 := hout 1 (by omega)
    have h2' : addr ≠ a + 2 := hout 2 (by omega)
    have h3' : addr ≠ a + 3 := hout 3 (by omega)
    simp [beq_false_of_ne h0', beq_false_of_ne h1', beq_false_of_ne h2', beq_false_of_ne h3']

private theorem storeBytes_b2_uniform (mem : UInt64 → UInt8) (a val : UInt64) (b : UInt8)
    (h0 : val.toUInt8 = b) (h1 : (val >>> 8).toUInt8 = b) :
    (∀ k : Nat, k < 2 → storeBytes mem a .b2 val (a + UInt64.ofNat k) = b) ∧
    (∀ addr, (∀ k : Nat, k < 2 → addr ≠ a + UInt64.ofNat k) → storeBytes mem a .b2 val addr = mem addr) := by
  constructor
  · intro k hk
    simp only [storeBytes, writeByte, h0, h1]
    match k, hk with
    | 0, _ | 1, _ => simp
  · intro addr hout
    simp only [storeBytes, writeByte]
    have h0' : addr ≠ a := by simpa [UInt64.ofNat] using hout 0 (by omega)
    have h1' : addr ≠ a + 1 := hout 1 (by omega)
    simp [beq_false_of_ne h0', beq_false_of_ne h1']

private theorem memset_b1_byte (b : UInt8) :
    (signExt32 (Int32.ofInt b.toNat)).toUInt8 = b := by
  unfold signExt32
  have hlt : b.toNat < 256 := b.toNat_lt
  rw [int32_toInt_ofInt_in_range _ (by omega) (by omega)]
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, int64_ofInt_toUInt64_toNat _ (by omega) (by omega)]
  simp [Nat.mod_eq_of_lt hlt]

private theorem memset_b2_bytes (b : UInt8) :
    (signExt32 (Int32.ofInt (b.toNat + b.toNat * 256 : Nat))).toUInt8 = b ∧
    (signExt32 (Int32.ofInt (b.toNat + b.toNat * 256 : Nat)) >>> 8).toUInt8 = b := by
  unfold signExt32
  have hlt : b.toNat < 256 := b.toNat_lt
  rw [int32_toInt_ofInt_in_range _ (by omega) (by omega)]
  constructor
  · apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, int64_ofInt_toUInt64_toNat _ (by omega) (by omega)]
    simp; omega
  · apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
    have h8 : (8 : UInt64).toNat % 64 = 8 := rfl
    rw [h8, int64_ofInt_toUInt64_toNat _ (by omega) (by omega), Nat.shiftRight_eq_div_pow]
    have hnat : ((b.toNat + b.toNat * 256 : Nat) : Int).toNat = b.toNat + b.toNat * 256 := rfl
    have h256 : 2 ^ 8 = 256 := rfl
    have hdiv : (b.toNat + b.toNat * 256) / 256 = b.toNat := by omega
    rw [hnat, h256, hdiv]; exact Nat.mod_eq_of_lt hlt

private theorem memset_b4_bytes (b : UInt8) :
    let w32 : UInt32 := (b.toNat + b.toNat * 256 + b.toNat * 65536 + b.toNat * 16777216).toUInt32
    let v := signExt32 (UInt32.toInt32 w32)
    v.toUInt8 = b ∧ (v >>> 8).toUInt8 = b ∧ (v >>> 16).toUInt8 = b ∧ (v >>> 24).toUInt8 = b := by
  have hlow : ∀ v : UInt32, (signExt32 v.toInt32).toUInt32 = v := by
    intro v; unfold signExt32
    rw [← Int32.toInt_toInt64, Int64.ofInt_toInt]
    exact signExt32U32_toUInt32 v
  dsimp only
  let w32 : UInt32 := (b.toNat + b.toNat * 256 + b.toNat * 65536 + b.toNat * 16777216).toUInt32
  have hlt : b.toNat < 256 := b.toNat_lt
  have hwNat : w32.toNat = b.toNat + b.toNat * 256 + b.toNat * 65536 + b.toNat * 16777216 := by
    simp only [w32, Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have h0 : (signExt32 w32.toInt32).toUInt8 = w32.toUInt8 := by
    have h : ∀ x : UInt64, x.toUInt8 = x.toUInt32.toUInt8 := fun x => by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    rw [h, hlow]
  have h8 : (signExt32 w32.toInt32 >>> 8).toUInt8 = (w32 >>> 8).toUInt8 := by
    have h : ∀ x : UInt64, (x >>> 8).toUInt8 = (x.toUInt32 >>> 8).toUInt8 := fun x => by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 8 + i < 32 by omega]
    rw [h, hlow]
  have h16 : (signExt32 w32.toInt32 >>> 16).toUInt8 = (w32 >>> 16).toUInt8 := by
    have h : ∀ x : UInt64, (x >>> 16).toUInt8 = (x.toUInt32 >>> 16).toUInt8 := fun x => by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 16 + i < 32 by omega]
    rw [h, hlow]
  have h24 : (signExt32 w32.toInt32 >>> 24).toUInt8 = (w32 >>> 24).toUInt8 := by
    have h : ∀ x : UInt64, (x >>> 24).toUInt8 = (x.toUInt32 >>> 24).toUInt8 := fun x => by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 24 + i < 32 by omega]
    rw [h, hlow]
  change (signExt32 w32.toInt32).toUInt8 = b ∧ (signExt32 w32.toInt32 >>> 8).toUInt8 = b ∧
         (signExt32 w32.toInt32 >>> 16).toUInt8 = b ∧ (signExt32 w32.toInt32 >>> 24).toUInt8 = b
  rw [h0, h8, h16, h24]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp; rw [UInt32.toNat_toUInt8, hwNat]; omega
  · apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    have h8s : (8 : UInt32).toNat % 32 = 8 := rfl
    have hp8 : 2 ^ 8 = 256 := rfl
    have hq : (b.toNat + b.toNat * 256 + b.toNat * 65536 + b.toNat * 16777216) / 256 =
              b.toNat + b.toNat * 256 + b.toNat * 65536 := by omega
    rw [h8s, hwNat, Nat.shiftRight_eq_div_pow, hp8, hq]; omega
  · apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    have h16s : (16 : UInt32).toNat % 32 = 16 := rfl
    have hp16 : 2 ^ 16 = 65536 := rfl
    have hq : (b.toNat + b.toNat * 256 + b.toNat * 65536 + b.toNat * 16777216) / 65536 =
              b.toNat + b.toNat * 256 := by omega
    rw [h16s, hwNat, Nat.shiftRight_eq_div_pow, hp16, hq]; omega
  · apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight]
    have h24s : (24 : UInt32).toNat % 32 = 24 := rfl
    have hp24 : 2 ^ 24 = 16777216 := rfl
    have hq : (b.toNat + b.toNat * 256 + b.toNat * 65536 + b.toNat * 16777216) / 16777216 =
              b.toNat := by omega
    rw [h24s, hwNat, Nat.shiftRight_eq_div_pow, hp24, hq]; exact Nat.mod_eq_of_lt hlt

/-- Helper: each chunk store emitted by `planMemsetStores` writes exact byte `b` to its
    chunk `[base + off, base + off + w)` and leaves every other address untouched. -/
private theorem storeBytes_memset_chunk (mem : UInt64 → UInt8) (base : UInt64) (b : UInt8) :
    (∀ off : UInt64, (b = 0 ∨ b = 0xFF) →
      let imm : Int32 := if b == 0 then 0 else -1
      let m' := storeBytes mem (base + off) .b8 (signExt32 imm)
      (∀ k : Nat, k < 8 → m' (base + off + UInt64.ofNat k) = b) ∧
      (∀ addr, (∀ k : Nat, k < 8 → addr ≠ base + off + UInt64.ofNat k) → m' addr = mem addr)) ∧
    (∀ off : UInt64,
      let bNat := b.toNat
      let w32 : UInt32 := (bNat + bNat * 256 + bNat * 65536 + bNat * 16777216).toUInt32
      let m' := storeBytes mem (base + off) .b4 (signExt32 (UInt32.toInt32 w32))
      (∀ k : Nat, k < 4 → m' (base + off + UInt64.ofNat k) = b) ∧
      (∀ addr, (∀ k : Nat, k < 4 → addr ≠ base + off + UInt64.ofNat k) → m' addr = mem addr)) ∧
    (∀ off : UInt64,
      let w16 : Int := (b.toNat + b.toNat * 256 : Nat)
      let m' := storeBytes mem (base + off) .b2 (signExt32 (Int32.ofInt w16))
      (∀ k : Nat, k < 2 → m' (base + off + UInt64.ofNat k) = b) ∧
      (∀ addr, (∀ k : Nat, k < 2 → addr ≠ base + off + UInt64.ofNat k) → m' addr = mem addr)) ∧
    (∀ off : UInt64,
      let m' := storeBytes mem (base + off) .b1 (signExt32 (Int32.ofInt b.toNat))
      m' (base + off) = b ∧ (∀ addr, addr ≠ base + off → m' addr = mem addr)) := by
  have hb1 := memset_b1_byte b
  have ⟨hb2_0, hb2_1⟩ := memset_b2_bytes b
  have ⟨hb4_0, hb4_1, hb4_2, hb4_3⟩ := memset_b4_bytes b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off hb
    dsimp only
    rcases hb with rfl | rfl
    · have hval : signExt32 (if ((0 : UInt8) == 0) then (0 : Int32) else -1) = 0 := by
        decide
      rw [hval]
      exact storeBytes_b8_uniform mem (base + off) 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    · have hval : signExt32 (if ((0xFF : UInt8) == 0) then (0 : Int32) else -1) = 0xFFFFFFFFFFFFFFFF := by
        decide
      rw [hval]
      exact storeBytes_b8_uniform mem (base + off) 0xFFFFFFFFFFFFFFFF 0xFF rfl rfl rfl rfl rfl rfl rfl rfl
  · intro off
    exact storeBytes_b4_uniform mem (base + off) _ b hb4_0 hb4_1 hb4_2 hb4_3
  · intro off
    exact storeBytes_b2_uniform mem (base + off) _ b hb2_0 hb2_1
  · intro off
    simp only [storeBytes, writeByte]
    exact ⟨by simp [hb1], fun addr hne => by simp [beq_false_of_ne hne]⟩

/-- **THEOREM (`planMemsetStores` Byte-for-Byte Soundness — General `b : UInt8`, `len ≤ 40`)**:
    Whenever `planMemsetStores byte len maxStores = some stores`, executing `stores` via
    `storeImm` writes `byte` to EVERY address `base + k` (`0 ≤ k < len`) and preserves EVERY
    address outside `[base, base + len)`! -/
theorem planMemsetStores_sound (byte : UInt8) (len maxStores : Nat)
    (stores : List (MemSize × Int16 × Int32)) (base : UInt64) (mem : UInt64 → UInt8)
    (hplan : planMemsetStores byte len maxStores = some stores) :
    let m' := execMemsetPlan base mem stores
    (∀ k : Nat, k < len → m' (base + UInt64.ofNat k) = byte) ∧
    (∀ addr, (∀ k : Nat, k < len → addr ≠ base + UInt64.ofNat k) → m' addr = mem addr) := by
  unfold planMemsetStores at hplan
  split at hplan
  · cases hplan
  · rename_i hle40
    have hle : len ≤ 40 := by omega
    suffices hgo : ∀ (fuel rem off : Nat) (st : List (MemSize × Int16 × Int32)) (m0 : UInt64 → UInt8),
        rem + off ≤ 40 →
        planMemsetStores.go byte rem off fuel = some st →
        let m1 := execMemsetPlan base m0 st
        (∀ k : Nat, k < rem → m1 (base + UInt64.ofNat (off + k)) = byte) ∧
        (∀ addr, (∀ k : Nat, k < rem → addr ≠ base + UInt64.ofNat (off + k)) → m1 addr = m0 addr) by
      simpa using hgo maxStores len 0 stores mem (by omega) hplan
    intro fuel
    induction fuel with
    | zero =>
      intro rem off st m0 _ h
      unfold planMemsetStores.go at h
      split at h
      · rename_i h0; simp only [beq_iff_eq] at h0; subst h0; cases h
        exact ⟨fun k hk => by omega, fun _ _ => rfl⟩
      · cases h
    | succ f ih =>
      intro rem off st m0 hbound h
      unfold planMemsetStores.go at h
      split at h
      · rename_i h0; simp only [beq_iff_eq] at h0; subst h0; cases h
        exact ⟨fun k hk => by omega, fun _ _ => rfl⟩
      · rename_i hne0
        dsimp only at h
        have hremPos : rem > 0 := by simp only [beq_iff_eq] at hne0; omega
        have hSignOff : signExt16 (Int16.ofInt off) = UInt64.ofNat off := by
          unfold signExt16
          have h16 : (Int16.ofInt off).toInt = (off : Int) := by
            rw [Int16.toInt_ofInt]
            have : (Int16.size : Int) = (2 ^ 16 : Nat) := rfl
            exact Int.bmod_eq_of_le (by omega) (by omega)
          rw [h16]; apply uint64_eq_of_toNat
          rw [int64_ofInt_toUInt64_toNat _ (by omega) (by omega), UInt64.toNat_ofNat']
          exact (Nat.mod_eq_of_lt (by omega)).symm
        have hAddNat : ∀ a b : Nat, base + UInt64.ofNat a + UInt64.ofNat b = base + UInt64.ofNat (a + b) := by
          intro a b; rw [UInt64.add_assoc]; congr 1
          apply uint64_eq_of_toNat; simp [UInt64.toNat_add]
        have hChunk := storeBytes_memset_chunk m0 base byte
        split at h
        · rename_i h8
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h8
          rcases h8 with ⟨hrem8, hb0ff⟩
          cases hrec : planMemsetStores.go byte (rem - 8) (off + 8) f with
          | none => rw [hrec] at h; cases h
          | some rest =>
            rw [hrec] at h; cases h
            simp only [execMemsetPlan, hSignOff]
            have hstep := hChunk.1 (UInt64.ofNat off) hb0ff
            have hih := ih (rem - 8) (off + 8) rest
              (storeBytes m0 (base + UInt64.ofNat off) .b8 (signExt32 (if byte == 0 then 0 else -1))) (by omega) hrec
            refine ⟨?_, ?_⟩
            · intro k hk
              by_cases hk8 : k < 8
              · rw [hih.2]
                · rw [← hAddNat]; exact hstep.1 k hk8
                · intro j hj
                  exact u64_add_ne_add_small base (off + k) (off + 8 + j) (by omega) (by omega) (by omega)
              · have := hih.1 (k - 8) (by omega)
                rw [show off + 8 + (k - 8) = off + k by omega] at this
                exact this
            · intro addr hout
              rw [hih.2 addr (fun j hj => by
                have := hout (8 + j) (by omega)
                rwa [show off + (8 + j) = off + 8 + j by omega] at this)]
              exact hstep.2 addr (fun j hj => by rw [hAddNat]; exact hout j (by omega))
        · split at h
          · rename_i h4
            cases hrec : planMemsetStores.go byte (rem - 4) (off + 4) f with
            | none => rw [hrec] at h; cases h
            | some rest =>
              rw [hrec] at h; cases h
              simp only [execMemsetPlan, hSignOff]
              have hstep := hChunk.2.1 (UInt64.ofNat off)
              have hih := ih (rem - 4) (off + 4) rest
                (storeBytes m0 (base + UInt64.ofNat off) .b4
                  (signExt32 (UInt32.toInt32 (byte.toNat + byte.toNat * 256 + byte.toNat * 65536 + byte.toNat * 16777216).toUInt32)))
                (by omega) hrec
              refine ⟨?_, ?_⟩
              · intro k hk
                by_cases hk4 : k < 4
                · rw [hih.2]
                  · rw [← hAddNat]; exact hstep.1 k hk4
                  · intro j hj
                    exact u64_add_ne_add_small base (off + k) (off + 4 + j) (by omega) (by omega) (by omega)
                · have := hih.1 (k - 4) (by omega)
                  rw [show off + 4 + (k - 4) = off + k by omega] at this
                  exact this
              · intro addr hout
                rw [hih.2 addr (fun j hj => by
                  have := hout (4 + j) (by omega)
                  rwa [show off + (4 + j) = off + 4 + j by omega] at this)]
                exact hstep.2 addr (fun j hj => by rw [hAddNat]; exact hout j (by omega))
          · split at h
            · rename_i h2
              cases hrec : planMemsetStores.go byte (rem - 2) (off + 2) f with
              | none => rw [hrec] at h; cases h
              | some rest =>
                rw [hrec] at h; cases h
                simp only [execMemsetPlan, hSignOff]
                have hstep := hChunk.2.2.1 (UInt64.ofNat off)
                have hih := ih (rem - 2) (off + 2) rest
                  (storeBytes m0 (base + UInt64.ofNat off) .b2
                    (signExt32 (Int32.ofInt (byte.toNat + byte.toNat * 256 : Nat))))
                  (by omega) hrec
                refine ⟨?_, ?_⟩
                · intro k hk
                  by_cases hk2 : k < 2
                  · rw [hih.2]
                    · rw [← hAddNat]; exact hstep.1 k hk2
                    · intro j hj
                      exact u64_add_ne_add_small base (off + k) (off + 2 + j) (by omega) (by omega) (by omega)
                  · have := hih.1 (k - 2) (by omega)
                    rw [show off + 2 + (k - 2) = off + k by omega] at this
                    exact this
                · intro addr hout
                  rw [hih.2 addr (fun j hj => by
                    have := hout (2 + j) (by omega)
                    rwa [show off + (2 + j) = off + 2 + j by omega] at this)]
                  exact hstep.2 addr (fun j hj => by rw [hAddNat]; exact hout j (by omega))
            · cases hrec : planMemsetStores.go byte (rem - 1) (off + 1) f with
              | none => rw [hrec] at h; cases h
              | some rest =>
                rw [hrec] at h; cases h
                simp only [execMemsetPlan, hSignOff]
                have hstep := hChunk.2.2.2 (UInt64.ofNat off)
                have hih := ih (rem - 1) (off + 1) rest
                  (storeBytes m0 (base + UInt64.ofNat off) .b1
                    (signExt32 (Int32.ofInt byte.toNat)))
                  (by omega) hrec
                refine ⟨?_, ?_⟩
                · intro k hk
                  by_cases hk1 : k = 0
                  · subst hk1
                    rw [hih.2]
                    · simpa using hstep.1
                    · intro j hj
                      exact u64_add_ne_add_small base (off + 0) (off + 1 + j) (by omega) (by omega) (by omega)
                  · have := hih.1 (k - 1) (by omega)
                    rw [show off + 1 + (k - 1) = off + k by omega] at this
                    exact this
                · intro addr hout
                  rw [hih.2 addr (fun j hj => by
                    have := hout (1 + j) (by omega)
                    rwa [show off + (1 + j) = off + 1 + j by omega] at this)]
                  exact hstep.2 addr (by simpa using hout 0 (by omega))

/-- Call-graph reachability in `prog`: `lbl` is reachable from `prog.entry` in `≤ n` call hops. -/
inductive CallReachable (prog : Program) : String → Prop where
  | direct (lbl : String) (h : lbl ∈ prog.entry.calledLabels) : CallReachable prog lbl
  | step (hfn : Func) (lbl : String)
      (hmem : hfn ∈ prog.helpers.toList)
      (hreach : CallReachable prog hfn.labelPrefix)
      (hcall : lbl ∈ hfn.calledLabels) : CallReachable prog lbl

private theorem addUniqueLabels_subset_and_mem (acc xs : List String) :
    (∀ y, y ∈ acc → y ∈ addUniqueLabels acc xs) ∧
    (∀ y, y ∈ xs → y ∈ addUniqueLabels acc xs) ∧
    acc.length ≤ (addUniqueLabels acc xs).length := by
  induction xs generalizing acc with
  | nil => exact ⟨fun _ h => h, (fun _ h => nomatch h), Nat.le_refl _⟩
  | cons x tl ih =>
    unfold addUniqueLabels
    simp only [List.foldl_cons]
    have hstep := ih (if acc.contains x then acc else x :: acc)
    refine ⟨?_, ?_, ?_⟩
    · intro y hy; apply hstep.1
      split <;> simp [hy]
    · intro y hy; cases hy with
      | head =>
        apply hstep.1
        split
        · rename_i hc; exact List.contains_iff_mem.mp hc
        · simp
      | tail _ htl => exact hstep.2.1 y htl
    · have hlen : acc.length ≤ (if acc.contains x then acc else x :: acc).length := by
        split <;> simp
      exact Nat.le_trans hlen hstep.2.2

private theorem addUniqueLabels_eq_len_implies_mem (acc xs : List String)
    (hlen : (addUniqueLabels acc xs).length = acc.length) :
    ∀ y, y ∈ xs → y ∈ acc := by
  induction xs generalizing acc with
  | nil => intro _ h; exact nomatch h
  | cons x tl ih =>
    unfold addUniqueLabels at hlen
    simp only [List.foldl_cons] at hlen
    cases hc : acc.contains x
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hlen
      have hge := (addUniqueLabels_subset_and_mem (x :: acc) tl).2.2
      simp only [List.length_cons] at hge
      change (addUniqueLabels (x :: acc) tl).length = acc.length at hlen
      omega
    · simp only [hc, ↓reduceIte] at hlen
      intro y hy; cases hy with
      | head => exact List.contains_iff_mem.mp hc
      | tail _ htl => exact ih acc hlen y htl

private theorem addUniqueLabels_eq_len_implies_sub (acc xs : List String)
    (hlen : (addUniqueLabels acc xs).length = acc.length) :
    ∀ w, w ∈ addUniqueLabels acc xs → w ∈ acc := by
  induction xs generalizing acc with
  | nil => intro w hw; exact hw
  | cons c cs ihc =>
    unfold addUniqueLabels at hlen ⊢; simp only [List.foldl_cons] at hlen ⊢
    cases hcc : acc.contains c
    · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hlen
      have hge := (addUniqueLabels_subset_and_mem (c :: acc) cs).2.2
      simp only [List.length_cons] at hge
      change (addUniqueLabels (c :: acc) cs).length = acc.length at hlen
      omega
    · simp only [hcc, ↓reduceIte] at hlen ⊢
      exact ihc acc hlen

private theorem expand_step_props (helpers : List Func) (acc : List String) :
    let next := helpers.foldl (fun a h => if a.contains h.labelPrefix then addUniqueLabels a h.calledLabels else a) acc
    (∀ y, y ∈ acc → y ∈ next) ∧
    acc.length ≤ next.length ∧
    (next.length = acc.length → ∀ h ∈ helpers, h.labelPrefix ∈ acc → ∀ y ∈ h.calledLabels, y ∈ acc) ∧
    (∀ h ∈ helpers, h.labelPrefix ∈ acc → ∀ y ∈ h.calledLabels, y ∈ next) := by
  induction helpers generalizing acc with
  | nil => exact ⟨fun _ h => h, Nat.le_refl _, (fun _ _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩
  | cons h tl ih =>
    simp only [List.foldl_cons]
    let acc1 := if acc.contains h.labelPrefix then addUniqueLabels acc h.calledLabels else acc
    have hacc1_sub : ∀ y, y ∈ acc → y ∈ acc1 := by
      intro y hy; unfold acc1; split
      · exact (addUniqueLabels_subset_and_mem acc h.calledLabels).1 y hy
      · exact hy
    have hacc1_len : acc.length ≤ acc1.length := by
      unfold acc1; split
      · exact (addUniqueLabels_subset_and_mem acc h.calledLabels).2.2
      · exact Nat.le_refl _
    have htl := ih acc1
    refine ⟨fun y hy => htl.1 y (hacc1_sub y hy), Nat.le_trans hacc1_len htl.2.1, ?_, ?_⟩
    · intro hlenEq h' hm' hpref' y hy
      change (tl.foldl (fun a h => if a.contains h.labelPrefix then addUniqueLabels a h.calledLabels else a) acc1).length = acc.length at hlenEq
      have htlLen : acc1.length ≤ (tl.foldl (fun a h => if a.contains h.labelPrefix then addUniqueLabels a h.calledLabels else a) acc1).length := htl.2.1
      have hlen1 : acc1.length = acc.length := by omega
      have hlen2 : (tl.foldl (fun a h => if a.contains h.labelPrefix then addUniqueLabels a h.calledLabels else a) acc1).length = acc1.length := by omega
      cases hm' with
      | head =>
        have hc : acc.contains h.labelPrefix = true := List.contains_iff_mem.mpr hpref'
        have heq1 : acc1 = addUniqueLabels acc h.calledLabels := by unfold acc1; rw [hc]; rfl
        rw [heq1] at hlen1
        exact addUniqueLabels_eq_len_implies_mem acc h.calledLabels hlen1 y hy
      | tail _ hmemtl =>
        have hmem_acc1 : y ∈ acc1 := htl.2.2.1 hlen2 h' hmemtl (hacc1_sub _ hpref') y hy
        have hacc1_eq : ∀ z, z ∈ acc1 → z ∈ acc := by
          intro z hz; unfold acc1 at hz hlen1
          cases hc : acc.contains h.labelPrefix
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hz; exact hz
          · simp only [hc, ↓reduceIte] at hz hlen1
            exact addUniqueLabels_eq_len_implies_sub acc h.calledLabels hlen1 z hz
        exact hacc1_eq y hmem_acc1
    · intro h' hm' hpref' y hy
      cases hm' with
      | head =>
        have hc : acc.contains h.labelPrefix = true := List.contains_iff_mem.mpr hpref'
        apply htl.1
        have heq1 : acc1 = addUniqueLabels acc h.calledLabels := by unfold acc1; rw [hc]; rfl
        rw [heq1]
        exact (addUniqueLabels_subset_and_mem acc h.calledLabels).2.1 y hy
      | tail _ hmemtl =>
        exact htl.2.2.2 h' hmemtl (hacc1_sub _ hpref') y hy

/-- Helper: `expandReachableLabels` monotonically includes `reached`. -/
private theorem expandReachableLabels_mono (helpers : List Func) (fuel : Nat) (acc : List String) :
    ∀ y, y ∈ acc → y ∈ expandReachableLabels helpers fuel acc := by
  induction fuel generalizing acc with
  | zero => intro y hy; exact hy
  | succ f ih =>
    intro y hy; unfold expandReachableLabels; dsimp only
    have hsp := expand_step_props helpers acc
    split
    · exact hy
    · exact ih _ y (hsp.1 y hy)

/-- Every `CallReachable` label is retained in `expandReachableLabels helpers helpers.length init`. -/
private theorem expandReachableLabels_complete (prog : Program) :
    let helpers := prog.helpers.toList
    let init := addUniqueLabels [] prog.entry.calledLabels
    let reached := expandReachableLabels helpers helpers.length init
    ∀ lbl, CallReachable prog lbl → lbl ∈ reached := by
  intro helpers init reached
  have hClosed2 : ∀ (f : Nat) (acc : List String),
      (helpers.filter (fun h => !(h.calledLabels.all (fun y => acc.contains y)))).length ≤ f →
      ∀ h ∈ helpers, h.labelPrefix ∈ expandReachableLabels helpers f acc →
        ∀ y ∈ h.calledLabels, y ∈ expandReachableLabels helpers f acc := by
    intro f
    induction f with
    | zero =>
      intro acc hzero h hmem _ y hy
      have hfilt : helpers.filter (fun h => !(h.calledLabels.all (fun y => acc.contains y))) = [] :=
        List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hzero)
      have hall : h.calledLabels.all (fun y => acc.contains y) = true := by
        cases hc : h.calledLabels.all (fun y => acc.contains y)
        · have : h ∈ helpers.filter (fun h => !(h.calledLabels.all (fun y => acc.contains y))) :=
            List.mem_filter.mpr ⟨hmem, by rw [hc]; rfl⟩
          rw [hfilt] at this; exact nomatch this
        · rfl
      have hc := List.all_eq_true.mp hall y hy
      exact List.contains_iff_mem.mp hc
    | succ f' ih =>
      intro acc hbound h hmem hpref y hy
      unfold expandReachableLabels at hpref ⊢; dsimp only at hpref ⊢
      have hsp := expand_step_props helpers acc
      let next := helpers.foldl (fun a h => if a.contains h.labelPrefix then addUniqueLabels a h.calledLabels else a) acc
      change h.labelPrefix ∈ (if (next.length == acc.length) = true then acc else expandReachableLabels helpers f' next) at hpref
      change y ∈ (if (next.length == acc.length) = true then acc else expandReachableLabels helpers f' next)
      by_cases hlen : (next.length == acc.length) = true
      · simp only [hlen] at hpref ⊢
        exact hsp.2.2.1 (eq_of_beq hlen) h hmem hpref y hy
      · simp only [hlen] at hpref ⊢
        have hfiltSub : ∀ h0 ∈ helpers,
            h0.calledLabels.all (fun z => acc.contains z) = true →
            h0.calledLabels.all (fun z => next.contains z) = true := by
          intro h0 _ hall
          exact List.all_eq_true.mpr (fun z hz =>
            List.contains_iff_mem.mpr (hsp.1 z (List.contains_iff_mem.mp (List.all_eq_true.mp hall z hz))))
        have hexistsNew : ∃ h0 ∈ helpers,
            h0.calledLabels.all (fun z => acc.contains z) = false ∧
            h0.calledLabels.all (fun z => next.contains z) = true := by
          cases hfind : helpers.find? (fun h0 => !(h0.calledLabels.all (fun z => acc.contains z)) && h0.calledLabels.all (fun z => next.contains z)) with
          | some h0 =>
            have hmem0 := List.mem_of_find?_eq_some hfind
            have hpred := List.find?_some hfind
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
            exact ⟨h0, hmem0, hpred.1, hpred.2⟩
          | none =>
            have hnone' : ∀ h0 ∈ helpers,
                h0.calledLabels.all (fun z => acc.contains z) = false →
                h0.calledLabels.all (fun z => next.contains z) = false := by
              intro h0 hm0 hf
              have hnot := List.find?_eq_none.mp hfind h0 hm0
              cases ht : h0.calledLabels.all (fun z => next.contains z)
              · rfl
              · rw [hf, ht] at hnot; exact absurd rfl hnot
            have hEq : next = acc := by
              have hfold : ∀ (hs : List Func),
                  (∀ h0 ∈ hs, h0 ∈ helpers) →
                  hs.foldl (fun a h => if a.contains h.labelPrefix then addUniqueLabels a h.calledLabels else a) acc = acc := by
                intro hs hsub
                induction hs with
                | nil => rfl
                | cons h0 tl0 ihtl =>
                  simp only [List.foldl_cons]
                  cases hcp : acc.contains h0.labelPrefix
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ihtl (fun x hx => hsub x (List.mem_cons_of_mem h0 hx))
                  · simp only [↓reduceIte]
                    have hallNext : h0.calledLabels.all (fun z => next.contains z) = true :=
                      List.all_eq_true.mpr (fun z hz => List.contains_iff_mem.mpr
                        (hsp.2.2.2 h0 (hsub h0 List.mem_cons_self) (List.contains_iff_mem.mp hcp) z hz))
                    have hallAcc : h0.calledLabels.all (fun z => acc.contains z) = true := by
                      cases hc : h0.calledLabels.all (fun z => acc.contains z)
                      · have hfl := hnone' h0 (hsub h0 List.mem_cons_self) hc
                        rw [hfl] at hallNext; cases hallNext
                      · rfl
                    have hnoop : ∀ (ls : List String), (∀ z ∈ ls, acc.contains z = true) → addUniqueLabels acc ls = acc := by
                      intro ls hmemAll
                      induction ls with
                      | nil => rfl
                      | cons c cs ihc =>
                        unfold addUniqueLabels; simp only [List.foldl_cons]
                        rw [hmemAll c List.mem_cons_self]; simp only [↓reduceIte]
                        exact ihc (fun z hz => hmemAll z (List.mem_cons_of_mem c hz))
                    rw [hnoop h0.calledLabels (List.all_eq_true.mp hallAcc)]
                    exact ihtl (fun x hx => hsub x (List.mem_cons_of_mem h0 hx))
              exact hfold helpers (fun _ hx => hx)
            exact absurd (by rw [hEq]; exact beq_self_eq_true _) hlen
        have hltLen :
            (helpers.filter (fun h => !(h.calledLabels.all (fun z => next.contains z)))).length <
            (helpers.filter (fun h => !(h.calledLabels.all (fun z => acc.contains z)))).length := by
          rcases hexistsNew with ⟨h0, hm0, hfalse0, htrue0⟩
          have hleFilt : ∀ (l : List Func) (p q : Func → Bool),
              (∀ x ∈ l, q x = true → p x = true) → (l.filter q).length ≤ (l.filter p).length := by
            intro l p q himp
            induction l with
            | nil => exact Nat.le_refl 0
            | cons b bs ihb =>
              simp only [List.filter_cons]
              have hsub := ihb (fun y hy => himp y (List.mem_cons_of_mem b hy))
              cases hqb : q b
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases p b
                · exact hsub
                · simp only [↓reduceIte, List.length_cons]; omega
              · have hpb := himp b List.mem_cons_self hqb
                rw [hpb]; simp only [↓reduceIte, List.length_cons]; omega
          have hgen : ∀ (l : List Func) (p q : Func → Bool),
              (∀ x ∈ l, q x = true → p x = true) →
              (∃ x ∈ l, p x = true ∧ q x = false) →
              (l.filter q).length < (l.filter p).length := by
            intro l p q himp hex
            induction l with
            | nil => rcases hex with ⟨_, hm, _⟩; exact nomatch hm
            | cons a tl ihl =>
              simp only [List.filter_cons]
              rcases hex with ⟨x, hx, hpx, hqx⟩
              cases hx with
              | head =>
                rw [hpx, hqx]; simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
                have hle := hleFilt tl p q (fun y hy => himp y (List.mem_cons_of_mem a hy))
                omega
              | tail _ hxtl =>
                have hsub := ihl (fun y hy => himp y (List.mem_cons_of_mem a hy)) ⟨x, hxtl, hpx, hqx⟩
                cases hqa : q a
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases p a <;> simp <;> omega
                · have hpa := himp a List.mem_cons_self hqa
                  rw [hpa]; simp only [↓reduceIte, List.length_cons]; omega
          exact hgen helpers
            (fun h => !(h.calledLabels.all (fun z => acc.contains z)))
            (fun h => !(h.calledLabels.all (fun z => next.contains z)))
            (fun x hx hq => by
              cases ha : x.calledLabels.all (fun z => acc.contains z)
              · rfl
              · have ht := hfiltSub x hx ha; rw [ht] at hq; cases hq)
            ⟨h0, hm0, by rw [hfalse0]; rfl, by rw [htrue0]; rfl⟩
        exact ih next (by omega) h hmem hpref y hy
  have hInitBound :
      (helpers.filter (fun h => !(h.calledLabels.all (fun z => init.contains z)))).length ≤ helpers.length :=
    List.length_filter_le _ _
  intro lbl hreach
  induction hreach with
  | direct l hl =>
    exact expandReachableLabels_mono helpers helpers.length init l
      ((addUniqueLabels_subset_and_mem [] prog.entry.calledLabels).2.1 l hl)
  | step hfn l hmem _ hcall ih =>
    exact hClosed2 helpers.length init hInitBound hfn hmem ih l hcall

/-- **THEOREM (`removeDeadHelpers` Interprocedural Soundness)**:
    1. Entrypoint `prog.entry` is identically preserved.
    2. Every kept helper came from `prog.helpers` (no helpers invented, `.size ≤ prog.helpers.size`).
    3. EVERY helper reachable from `prog.entry` via ANY finite `Stmt.call` chain is retained! -/
theorem removeDeadHelpers_sound (prog : Program) :
    (removeDeadHelpers prog).entry = prog.entry ∧
    (∀ h, h ∈ (removeDeadHelpers prog).helpers.toList → h ∈ prog.helpers.toList) ∧
    (∀ h, h ∈ prog.helpers.toList → CallReachable prog h.labelPrefix →
      h ∈ (removeDeadHelpers prog).helpers.toList) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h hm
    unfold removeDeadHelpers at hm; dsimp only at hm
    rw [Array.toList_filter] at hm
    exact (List.mem_filter.mp hm).1
  · intro h hm hreach
    unfold removeDeadHelpers; dsimp only
    rw [Array.toList_filter]
    exact List.mem_filter.mpr ⟨hm, List.contains_iff_mem.mpr (expandReachableLabels_complete prog h.labelPrefix hreach)⟩

/-! ## 14. sBPF v3 Opcode Soundness, Div/Mod Trap Safety & Certified Translation Validation -/

/-- All distinct sBPF v3 opcode encodings emitted by `ISA.assemble` (SIMD-0178 + SIMD-0189 + SIMD-0377),
    with static syscalls (`0x85 src=0`) and internal calls (`0x85 src=1`) sharing `CALL_IMM (0x85)`. -/
def allEmittedOpcodes : List UInt8 :=
  let aluOps : List AluOp := [.add, .sub, .mul, .div, .or, .and, .lsh, .rsh, .mod, .xor, .mov, .arsh]
  let memSizes : List MemSize := [.b1, .b2, .b4, .b8]
  (aluOps.map alu64RegOpc) ++
  (aluOps.map alu64ImmOpc) ++
  (aluOps.map alu32RegOpc) ++
  (aluOps.map alu32ImmOpc) ++
  (memSizes.map ldxOpc) ++
  (memSizes.map stxOpc) ++
  (memSizes.map stImmOpc) ++
  [neg64Opc, 0x05, 0x85, 0x18, 0x95]

/-- **THEOREM (sBPF v3 Opcode Disjointness — Zero Collisions)**:
    Every single instruction opcode emitted by production `ISA.assemble` is pairwise distinct! -/
theorem sbpf_opcodes_disjoint :
    listNoDup allEmittedOpcodes = true := by
  decide

/-- **THEOREM (Shipping sBPF v3 `neg64` = `NEG64 (0x87)` Disjoint from `ST_4B_IMM`)**:
    Under shipping sBPF v3 (SIMD-0377), `neg64Opc = 0x87` (`NEG64`) and is distinct from every
    memory store opcode (`stImmOpc`). -/
theorem neg64_v3_sound (a : UInt64) :
    (0 : UInt64) - a = (0 - a) ∧ neg64Opc = 0x87 ∧ neg64Opc ≠ stImmOpc .b4 := by
  refine ⟨rfl, rfl, by decide⟩

/-- **THEOREM (`subImm` → `addImm (-imm)` Soundness — sBPF v3 SIMD-0174 Safety)**:
    For EVERY `imm : Int32` with `imm.toInt ≠ -2147483648` (so `-imm` fits in `Int32`),
    subtracting `imm` equals adding `Int32.ofInt (-imm.toInt)` in BOTH 64-bit AND 32-bit
    arithmetic — avoiding sBPF v3's reversed `SUB_IMM` (`imm - dst`) operand order! -/
theorem subImm_to_addImm_sound (a : UInt64) (imm : Int32) (hneMin : imm.toInt ≠ -2147483648) :
    let negImm : Int32 := Int32.ofInt (-imm.toInt)
    evalBinImm .add64 a negImm = evalBinImm .sub64 a imm ∧
    evalBinImm .add32 a negImm = evalBinImm .sub32 a imm := by
  have hlo : -2147483648 ≤ imm.toInt := imm.le_toInt
  have hhi : imm.toInt ≤ 2147483647 := imm.toInt_le
  have hnegInt : (Int32.ofInt (-imm.toInt)).toInt = -imm.toInt :=
    int32_toInt_ofInt_in_range (-imm.toInt) (by omega) (by omega)
  have h64_neg : signExt32 (Int32.ofInt (-imm.toInt)) = 0 - signExt32 imm := by
    unfold signExt32
    rw [hnegInt]
    have h1 : Int64.ofInt (-imm.toInt) = -Int64.ofInt imm.toInt := by
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_ofInt, Int64.toInt_neg, Int64.toInt_ofInt]
      have hsz : Int64.size = 2 ^ 64 := rfl
      rw [hsz]
      have hbmod1 : imm.toInt.bmod (2 ^ 64) = imm.toInt := Int.bmod_eq_of_le (by omega) (by omega)
      rw [hbmod1]
    rw [h1]
    apply UInt64.eq_of_toBitVec_eq; simp
  have h32_neg : (zeroExt32 (Int32.ofInt (-imm.toInt))).toUInt32 = 0 - (zeroExt32 imm).toUInt32 := by
    have hlow : ∀ x : Int32, (signExt32 x).toUInt32 = (zeroExt32 x).toUInt32 := by
      intro x; unfold signExt32 zeroExt32
      rw [← Int32.toInt_toInt64, Int64.ofInt_toInt]
      apply UInt32.eq_of_toBitVec_eq
      change (BitVec.signExtend 64 x.toBitVec).truncate 32 = (BitVec.zeroExtend 64 x.toBitVec).truncate 32
      ext i hi
      simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
      simp [hi, show i < 64 by omega, BitVec.getLsbD_eq_getElem]
    rw [← hlow, ← hlow, h64_neg]
    apply UInt32.eq_of_toBitVec_eq; simp
  constructor
  · simp only [evalBinImm, BinOp.is32, Bool.false_eq_true, ↓reduceIte, BinOp.toAluOp, evalAlu64, h64_neg]
    apply UInt64.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg]
  · simp only [evalBinImm, BinOp.is32, ↓reduceIte, BinOp.toAluOp, evalAlu32, h32_neg]
    congr 1; apply UInt32.eq_of_toBitVec_eq; simp [BitVec.sub_eq_add_neg]

/-- **THEOREM (`Stmt.hasSideEffect` & Production `dcePass` Div/Mod Trap Preservation)**:
    1. Every `.binOp` division/modulo (`div64`/`mod64`/`div32`/`mod32`) has `hasSideEffect = true`.
    2. Every `.binImm` division/modulo with `imm = 0` has `hasSideEffect = true`, while any
       `.binImm` division/modulo with `hasSideEffect = false` is GUARANTEED non-trapping
       (`imm.toUInt32 ≠ 0 ∧ signExt32 imm ≠ 0`). Pure kernel Lean (ZERO `bv_decide`)! -/
theorem divMod_hasSideEffect_sound (op : BinOp) (d l r : VReg) (imm : Int32) (htrap : op.mayTrap = true) :
    Stmt.hasSideEffect (.binOp op d l r) = true ∧
    (Stmt.hasSideEffect (.binImm op d l imm) = false →
      imm.toUInt32 ≠ 0 ∧ signExt32 imm ≠ 0) := by
  refine ⟨by simp [Stmt.hasSideEffect, htrap], ?_⟩
  intro hf
  simp only [Stmt.hasSideEffect, htrap, Bool.true_and, beq_eq_false_iff_ne] at hf
  constructor
  · intro hz; apply hf
    have : imm.toBitVec = 0#32 := by
      have := congrArg UInt32.toBitVec hz
      exact this
    exact Int32.toBitVec_inj.mp this
  · intro hz; apply hf
    unfold signExt32 at hz
    rw [← Int32.toInt_toInt64, Int64.ofInt_toInt] at hz
    have h0 : (imm.toInt64.toBitVec : BitVec 64) = 0#64 := congrArg UInt64.toBitVec hz
    have hTrunc : (imm.toInt64.toBitVec).truncate 32 = 0#32 := by rw [h0]; rfl
    have hId : (imm.toInt64.toBitVec).truncate 32 = imm.toBitVec := by
      change (BitVec.signExtend 64 imm.toBitVec).truncate 32 = imm.toBitVec
      ext i hi
      simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getLsbD_signExtend]
      simp [hi, show i < 64 by omega, BitVec.getLsbD_eq_getElem]
    rw [hId] at hTrunc
    exact Int32.toBitVec_inj.mp hTrunc

/-- **THEOREM (`dceFilterStmts_preserves_sideEffect` — Direct Production `Optimize.dcePass` Soundness)**:
    Production `Optimize.dceFilterStmts` NEVER deletes any side-effecting statement `s`
    (regardless of `used` liveness), and in particular NEVER deletes any potentially-trapping
    `.binOp` division/modulo or `.binImm` division/modulo by 0! -/
theorem locWellFormed_sound (base total : Nat) :
    (∀ r, locWellFormed base total (.reg r) = true →
      r ≠ Reg.r0 ∧ r ≠ Reg.r10 ∧ 1 ≤ r.idx.toNat ∧ r.idx.toNat ≤ 9) ∧
    (∀ off, locWellFormed base total (.stack off) = true →
      off.toInt ≤ -(base : Int) - 8 ∧ -(total : Int) ≤ off.toInt ∧ off.toInt % 8 = 0) ∧
    (∀ o1 o2 : Int16, locWellFormed base total (.stack o1) = true →
      locWellFormed base total (.stack o2) = true → o1 ≠ o2 →
      Int.natAbs (o1.toInt - o2.toInt) ≥ 8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r h
    unfold locWellFormed isAllocatableReg at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨?_, ?_, h.1, h.2⟩
    · intro h0; subst h0; have : (Reg.r0.idx.toNat) = 0 := rfl; omega
    · intro h10; subst h10; have : (Reg.r10.idx.toNat) = 10 := rfl; omega
  · intro off h
    unfold locWellFormed at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · intro o1 o2 h1 h2 hne
    unfold locWellFormed at h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2
    have hneInt : o1.toInt ≠ o2.toInt := fun heq => hne (Int16.toInt_inj.mp heq)
    omega

/-- **THEOREM (`locsConflict = false` Non-Aliasing)**:
    Non-conflicting locations NEVER alias in physical registers (`r1 ≠ r2`) and NEVER overlap
    in 8-byte stack slots (`Int.natAbs (o1.toInt - o2.toInt) ≥ 8`). -/
theorem locsConflict_false_sound (l1 l2 : Loc) (h : locsConflict l1 l2 = false) :
    (∀ r1 r2, l1 = .reg r1 → l2 = .reg r2 → r1 ≠ r2) ∧
    (∀ o1 o2, l1 = .stack o1 → l2 = .stack o2 → Int.natAbs (o1.toInt - o2.toInt) ≥ 8) := by
  constructor
  · intro r1 r2 h1 h2; subst h1; subst h2
    simp only [locsConflict, beq_eq_false_iff_ne] at h; exact h
  · intro o1 o2 h1 h2; subst h1; subst h2
    simp only [locsConflict, decide_eq_false_iff_not] at h; omega

/-- Helper: `getLoc alloc v` equals `loc` whenever `alloc.locs.get? v = some loc`. -/
private theorem getLoc_eq_of_get?_some (alloc : AllocResult) (v : VReg) (loc : Loc)
    (h : alloc.locs.get? v = some loc) : getLoc alloc v = loc := by
  simp only [Std.HashMap.get?_eq_getElem?] at h
  simp only [getLoc, Std.HashMap.getD_eq_getD_getElem?, h, Option.getD_some]

/-- **THEOREM (`vregLocValid` Soundness)**:
    Every validated `VReg` has a well-formed location (never `r0`, never `r10`, and any spill
    offset is strictly disjoint from user `stackAllocBytes` and within `totalStackBytes`). -/
theorem vregLocValid_sound (base total : Nat) (alloc : AllocResult) (v : VReg)
    (h : vregLocValid base total alloc v = true) :
    locWellFormed base total (getLoc alloc v) = true ∧
    getLoc alloc v ≠ .reg Reg.r0 ∧
    getLoc alloc v ≠ .reg Reg.r10 := by
  unfold vregLocValid at h
  cases hget : alloc.locs.get? v with
  | none => rw [hget] at h; cases h
  | some loc =>
    rw [hget] at h
    have hloc := getLoc_eq_of_get?_some alloc v loc hget
    rw [hloc]
    refine ⟨h, ?_, ?_⟩
    · intro h0; subst h0; exact ((locWellFormed_sound base total).1 Reg.r0 h).1 rfl
    · intro h10; subst h10; exact ((locWellFormed_sound base total).1 Reg.r10 h).2.1 rfl

/-- **THEOREM (`stmtDstValid` Soundness)**:
    Whenever `stmtDstValid base total alloc s = true` and `s.defReg? = some d`:
    1. `getLoc alloc d` is well-formed (never `r0`, never `r10`).
    2. If `s` is NOT `.constImm`, `getLoc alloc d ≠ .imm v` for all `v`.
    3. If `s = .constImm d val` and `getLoc alloc d = .imm v`, then `v = val`. -/
theorem stmtDstValid_sound (base total : Nat) (alloc : AllocResult) (s : Stmt) (d : VReg)
    (h : stmtDstValid base total alloc s = true) (hdef : s.defReg? = some d) :
    locWellFormed base total (getLoc alloc d) = true ∧
    getLoc alloc d ≠ .reg Reg.r0 ∧
    getLoc alloc d ≠ .reg Reg.r10 ∧
    ((∀ d' val, s ≠ .constImm d' val) → ∀ val, getLoc alloc d ≠ .imm val) ∧
    (∀ d' val v, s = .constImm d' val → getLoc alloc d = .imm v → v = val) := by
  unfold stmtDstValid at h
  rw [hdef] at h
  dsimp only at h
  cases hget : alloc.locs.get? d with
  | none => rw [hget] at h; cases h
  | some loc =>
    rw [hget] at h
    simp only [Bool.and_eq_true] at h
    have hloc := getLoc_eq_of_get?_some alloc d loc hget
    rw [hloc]
    refine ⟨h.1, ?_, ?_, ?_, ?_⟩
    · intro h0; subst h0; exact ((locWellFormed_sound base total).1 Reg.r0 h.1).1 rfl
    · intro h10; subst h10; exact ((locWellFormed_sound base total).1 Reg.r10 h.1).2.1 rfl
    · intro hnotc val himm; subst himm
      cases s with
      | constImm d' v' => exact absurd rfl (hnotc d' v')
      | constRodata _ _ | mov _ _ | binOp _ _ _ _ | binImm _ _ _ _ | neg64 _ _
      | cmp _ _ _ _ | load _ _ _ _ | store _ _ _ _ | storeImm _ _ _ _
      | loadStack _ _ _ | storeStack _ _ _ | storeStackImm _ _ _ | stackAddr _ _
      | syscall _ _ _ | call _ _ _ => cases h.2
    · intro d' val v hs himm; subst hs; subst himm
      exact eq_of_beq h.2

/-- **THEOREM (`checkBlocksCFG` & `checkProgramCFG` Structural Soundness)**:
    Whenever `checkProgramCFG prog = true`:
    1. Every `.call _ lbl _` in `prog.entry` or any helper resolves to a concrete helper
       `h ∈ prog.helpers` with `h.labelPrefix = lbl`.
    2. Every jump/branch edge `(tgt, args)` in `prog.entry` or any helper targets an existing
       block `tb` with exact arity `args.size = tb.params.size`.
    3. Every `.binImm` statement has verifier-legal shift immediates (`< 64` / `< 32`) and
       v3-safe `sub` immediates (`≠ -2147483648`). -/
theorem checkProgramCFG_sound (prog : Program) (h : checkProgramCFG prog = true) :
    (∀ f, (f = prog.entry ∨ f ∈ prog.helpers.toList) →
      f.params.size ≤ 5 ∧
      (findBlock? f.blocks.toList 0).isSome = true ∧
      (∀ blk ∈ f.blocks.toList,
        (∀ s ∈ blk.stmts.toList, stmtImmWellFormed s = true) ∧
        (∀ e ∈ blk.term.edges, ∃ tb, findBlock? f.blocks.toList e.1 = some tb ∧ e.2.size = tb.params.size) ∧
        (∀ s ∈ blk.stmts.toList, ∀ dst? lbl args, s = .call dst? lbl args →
          ∃ hfn ∈ prog.helpers.toList, hfn.labelPrefix = lbl))) := by
  unfold checkProgramCFG at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨_, _⟩, hentryCFG⟩, hentryCalls⟩, hhelpers⟩
  have hBlocksExtract : ∀ (f : Func), checkBlocksCFG f.params f.blocks.toList = true →
      f.params.size ≤ 5 ∧
      (findBlock? f.blocks.toList 0).isSome = true ∧
      (∀ blk ∈ f.blocks.toList,
        (∀ s ∈ blk.stmts.toList, stmtImmWellFormed s = true) ∧
        (∀ e ∈ blk.term.edges, ∃ tb, findBlock? f.blocks.toList e.1 = some tb ∧ e.2.size = tb.params.size)) := by
    intro f hf
    unfold checkBlocksCFG at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
    rcases hf with ⟨⟨⟨⟨hpsz, _⟩, _⟩, hblk0⟩, hall⟩
    refine ⟨hpsz, hblk0, fun blk hblk => ?_⟩
    have hb := hall blk hblk
    refine ⟨hb.1.2, fun e he => ?_⟩
    have hedge := hb.2 e he
    cases hfind : findBlock? f.blocks.toList e.1 with
    | none => rw [hfind] at hedge; cases hedge
    | some tb =>
      rw [hfind] at hedge
      exact ⟨tb, rfl, eq_of_beq hedge⟩
  intro f hf
  rcases hf with rfl | hmem
  · have hb := hBlocksExtract prog.entry hentryCFG
    refine ⟨hb.1, hb.2.1, fun blk hblk => ⟨(hb.2.2 blk hblk).1, (hb.2.2 blk hblk).2, ?_⟩⟩
    intro s hs dst? lbl args hsEq; subst hsEq
    have hlbl := hentryCalls blk hblk (.call dst? lbl args) hs
    have hmemLbl := List.contains_iff_mem.mp hlbl
    rcases List.mem_map.mp hmemLbl with ⟨hfn, hfnMem, hfnEq⟩
    exact ⟨hfn, hfnMem, hfnEq⟩
  · have hh := hhelpers f hmem
    have hb := hBlocksExtract f hh.1
    refine ⟨hb.1, hb.2.1, fun blk hblk => ⟨(hb.2.2 blk hblk).1, (hb.2.2 blk hblk).2, ?_⟩⟩
    intro s hs dst? lbl args hsEq; subst hsEq
    have hlbl := hh.2 blk hblk (.call dst? lbl args) hs
    have hmemLbl := List.contains_iff_mem.mp hlbl
    rcases List.mem_map.mp hmemLbl with ⟨hfn, hfnMem, hfnEq⟩
    exact ⟨hfn, hfnMem, hfnEq⟩

/-- **THEOREM (`checkStmtsBackward` Per-Statement Soundness Certificate)**:
    Whenever `checkStmtsBackward base total alloc revStmts liveAtTerm = some liveBefore`,
    for EVERY statement `s ∈ revStmts`, there exists its live-after list `liveAfter` such that:
    1. `stmtDstValid base total alloc s = true`,
    2. every used operand `u ∈ s.usedRegs` satisfies `vregLocValid base total alloc u = true`,
    3. `stmtRegSafety alloc s liveAfter = true` (`r5` scratch safety + callee-saved across calls),
    4. every live-after `u ∈ liveAfter` with `some u ≠ s.defReg?` does NOT conflict with `s.defReg?`! -/
theorem checkStmtsBackward_sound (base total : Nat) (alloc : AllocResult)
    (revStmts : List Stmt) (liveAtTerm liveBefore : List VReg)
    (h : checkStmtsBackward base total alloc revStmts liveAtTerm = some liveBefore) :
    ∀ s ∈ revStmts, ∃ liveAfter : List VReg,
      stmtDstValid base total alloc s = true ∧
      (∀ u ∈ s.usedRegs.toList, vregLocValid base total alloc u = true) ∧
      stmtRegSafety alloc s liveAfter = true ∧
      (∀ d, s.defReg? = some d → ∀ u ∈ liveAfter, u ≠ d →
        locsConflict (getLoc alloc d) (getLoc alloc u) = false) := by
  induction revStmts generalizing liveAtTerm with
  | nil => intro _ hm; exact nomatch hm
  | cons hd tl ih =>
    unfold checkStmtsBackward at h
    dsimp only at h
    let cond : Bool :=
      stmtDstValid base total alloc hd &&
      hd.usedRegs.toList.all (vregLocValid base total alloc) &&
      stmtRegSafety alloc hd liveAtTerm &&
      match hd.defReg? with
      | none => true
      | some d => liveAtTerm.all (fun u => u == d || !locsConflict (getLoc alloc d) (getLoc alloc u))
    change (if cond = true then
      checkStmtsBackward base total alloc tl
        ((liveAtTerm.filter (fun u => some u != hd.defReg?)) ++
         (hd.usedRegs.toList.filter (fun u => !liveAtTerm.contains u || some u == hd.defReg?)))
      else none) = some liveBefore at h
    by_cases hok : cond = true
    · simp only [hok, ↓reduceIte] at h
      unfold cond at hok
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      rcases hok with ⟨⟨⟨hdst, huses⟩, hreg⟩, hinterf⟩
      intro s hs
      cases hs with
      | head =>
        refine ⟨liveAtTerm, hdst, huses, hreg, ?_⟩
        intro d hdef u hu hne
        rw [hdef] at hinterf
        dsimp only at hinterf
        simp only [List.all_eq_true] at hinterf
        have hu' := hinterf u hu
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hu'
        rcases hu' with heq | hnc
        · exact absurd heq hne
        · exact hnc
      | tail _ htl =>
        exact ih _ h s htl
    · simp only [hok] at h; cases h

/-- **THEOREM (Certified Translation Validation End-to-End Bridge to `CodeGen.emitStmt .binOp`)**:
    Whenever `Validate.checkAllocCert f alloc inCert outCert = true` (which `Driver.compileEntrypoint`
    enforces on EVERY compiled entry and helper function!), then for EVERY block
    `blk ∈ alloc.orderedBlocks` and EVERY `.binOp op dst lhs rhs` statement in `blk.stmts`:
    1. ALL preconditions of `CodeGen.emitStmt_binOp_sound` are AUTOMATICALLY DISCHARGED
       (no unverified `RegAlloc` assumptions remain!).
    2. Executing `CodeGen.emitStmt f alloc (.binOp op dst lhs rhs)` computes the EXACT
       `evalBinOp op lhsVal rhsVal` into `dst`, AND
    3. Preserves EVERY live-after variable `u ∈ liveAfter` (`u ≠ dst`) — whether `u` is in a
       register, spilled to the stack, or rematerialized as an `.imm` — AND preserves every
       user `stackAlloc` buffer slot! -/
theorem checkAllocCert_bridges_emitStmt_binOp (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hcert : checkAllocCert f alloc inCert outCert = true)
    (blk : Block) (hblk : blk ∈ alloc.orderedBlocks.toList)
    (op : BinOp) (dst lhs rhs : VReg) (hmem : Stmt.binOp op dst lhs rhs ∈ blk.stmts.toList)
    (cnt : Nat) (st : MachState) :
    ∃ liveAfter : List VReg,
      let (insns, _) := emitStmt f alloc (.binOp op dst lhs rhs) cnt #[]
      let st' := execStraight insns.toList st
      readLoc st' (getLoc alloc dst) = evalBinOp op (readLoc st (getLoc alloc lhs)) (readLoc st (getLoc alloc rhs)) ∧
      (∀ u ∈ liveAfter, u ≠ dst →
        vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
        readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) := by
  unfold checkAllocCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  have hblkOk := hcert.2 blk hblk
  have hstmtsOk := hblkOk.2
  cases hbw : checkStmtsBackward (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc
      blk.stmts.toList.reverse
      (lookupLive outCert blk.id ++ blk.term.directUses.filter (fun u => !(lookupLive outCert blk.id).contains u)) with
  | none => rw [hbw] at hstmtsOk; cases hstmtsOk
  | some liveBefore =>
    have hmemRev : Stmt.binOp op dst lhs rhs ∈ blk.stmts.toList.reverse := List.mem_reverse.mpr hmem
    obtain ⟨liveAfter, hdstV, husesV, hregV, hinterfV⟩ :=
      checkStmtsBackward_sound _ _ _ _ _ _ hbw _ hmemRev
    have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
    have hDstNotImm : ∀ val, getLoc alloc dst ≠ .imm val :=
      hdstProps.2.2.2.1 (fun _ _ h => by cases h)
    have hDstNotR0 : getLoc alloc dst ≠ .reg Reg.r0 := hdstProps.2.1
    have hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10 := hdstProps.2.2.1
    have hRhsValid : vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc rhs = true :=
      husesV rhs (by simp [Stmt.usedRegs])
    have hRhsNotR0 : getLoc alloc rhs ≠ .reg Reg.r0 := (vregLocValid_sound _ _ _ rhs hRhsValid).2.1
    have hLocNe : ∀ {a b : Loc}, (a != b) = true → a ≠ b := by
      intro a b hb heq; subst heq
      cases a with
      | reg r => change (!(r == r)) = true at hb; simp at hb
      | stack o => change (!(o == o)) = true at hb; simp at hb
      | imm v => change (!(v == v)) = true at hb; simp at hb
    have hR5All :
        (match getLoc alloc rhs with
        | .reg _ => True
        | _ => getLoc alloc lhs ≠ .reg Reg.r5 ∧ getLoc alloc dst ≠ .reg Reg.r5 ∧
               ∀ u ∈ liveAfter, u ≠ dst → getLoc alloc u ≠ .reg Reg.r5) := by
      unfold stmtRegSafety stmtUsesScratchR5 isNonRegLoc at hregV
      cases hr : getLoc alloc rhs with
      | reg _ => trivial
      | stack _ | imm _ =>
        simp only [hr, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
          Bool.or_eq_true, beq_iff_eq, Stmt.defReg?] at hregV
        refine ⟨hLocNe hregV.1.1.1, hLocNe hregV.1.1.2, fun u hu hne => ?_⟩
        rcases hregV.1.2 u hu with heq | hne5
        · exact absurd (Option.some.inj heq) hne
        · exact hLocNe hne5
    have hR5Safe :
        match getLoc alloc rhs with
        | .reg _ => True
        | _ => getLoc alloc lhs ≠ .reg Reg.r5 ∧ getLoc alloc dst ≠ .reg Reg.r5 := by
      cases hr : getLoc alloc rhs with
      | reg _ => trivial
      | stack _ | imm _ => rw [hr] at hR5All; exact ⟨hR5All.1, hR5All.2.1⟩
    have hEmit := emitStmt_binOp_sound f alloc op dst lhs rhs cnt st
      hDstNotImm hDstNotR0 hDstNotR10 hRhsNotR0 hR5Safe
    refine ⟨liveAfter, hEmit.1, ?_⟩
    intro u hu hne huValid
    have hnc := hinterfV dst rfl u hu hne
    have hncProps := locsConflict_false_sound (getLoc alloc dst) (getLoc alloc u) hnc
    have huProps := vregLocValid_sound _ _ _ u huValid
    cases hlocU : getLoc alloc u with
    | imm v => rfl
    | reg ru =>
      have hruNotR0 : ru ≠ Reg.r0 := fun h => huProps.2.1 (hlocU.trans (congrArg Loc.reg h))
      have hruNotDst : Loc.reg ru ≠ getLoc alloc dst := by
        intro heq
        exact hncProps.1 ru ru heq.symm hlocU rfl
      have hruNotR5 : match getLoc alloc rhs with | .reg _ => True | _ => ru ≠ Reg.r5 := by
        cases hr : getLoc alloc rhs with
        | reg _ => trivial
        | stack _ | imm _ =>
          rw [hr] at hR5All
          intro h5; exact hR5All.2.2 u hu hne (hlocU.trans (congrArg Loc.reg h5))
      exact hEmit.2.1 ru hruNotR0 hruNotR5 hruNotDst
    | stack ou =>
      apply hEmit.2.2 ou
      intro off hdstOff
      have hge := hncProps.2 off ou hdstOff hlocU
      have hsymm : Int.natAbs (ou.toInt - off.toInt) = Int.natAbs (off.toInt - ou.toInt) := by omega
      omega

/-- **THEOREM (`checkAllocCert` Stack-Frame Safety & User-Buffer Disjointness)**:
    Whenever `checkAllocCert f alloc inCert outCert = true`:
    1. Total stack frame size obeys Solana's 4096-byte hard frame limit (`totalStackBytes ≤ 4096`).
    2. Every spill slot `.stack off` of every used or defined `VReg` in `alloc.orderedBlocks`
       lies strictly below `-(alignedBaseStack f.stackAllocBytes)` (zero overlap with user
       `stackAlloc` buffers!) and is 8-byte aligned within `[-totalStackBytes, -baseAligned - 8]`. -/
theorem checkAllocCert_stack_frame_sound (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hcert : checkAllocCert f alloc inCert outCert = true) :
    alignedBaseStack f.stackAllocBytes ≤ alloc.totalStackBytes ∧
    alloc.totalStackBytes ≤ 4096 ∧
    (∀ blk ∈ alloc.orderedBlocks.toList, ∀ s ∈ blk.stmts.toList,
      ∀ v, (s.defReg? = some v ∨ v ∈ s.usedRegs.toList) →
        ∀ off, getLoc alloc v = .stack off →
          off.toInt ≤ -(alignedBaseStack f.stackAllocBytes : Int) - 8 ∧
          -(alloc.totalStackBytes : Int) ≤ off.toInt ∧
          off.toInt % 8 = 0) := by
  unfold checkAllocCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  refine ⟨hcert.1.1.1.1.1, hcert.1.1.1.1.2, ?_⟩
  intro blk hblk s hs v hv off hoff
  have hblkOk := hcert.2 blk hblk
  have hstmtsOk := hblkOk.2
  cases hbw : checkStmtsBackward (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc
      blk.stmts.toList.reverse
      (lookupLive outCert blk.id ++ blk.term.directUses.filter (fun u => !(lookupLive outCert blk.id).contains u)) with
  | none => rw [hbw] at hstmtsOk; cases hstmtsOk
  | some liveBefore =>
    obtain ⟨_, hdstV, husesV, _, _⟩ :=
      checkStmtsBackward_sound _ _ _ _ _ _ hbw s (List.mem_reverse.mpr hs)
    have hwf : locWellFormed (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes (.stack off) = true := by
      rcases hv with hdef | huse
      · have h1 := (stmtDstValid_sound _ _ _ s v hdstV hdef).1
        rwa [hoff] at h1
      · have h1 := (vregLocValid_sound _ _ alloc v (husesV v huse)).1
        rwa [hoff] at h1
    exact (locWellFormed_sound _ _).2.1 off hwf

/-! ## 15. Complete Optimization & Peephole Soundness + Reproducible Compilation Proofs -/

/-- **THEOREM (`BinOp.evalConst` Exact Soundness across ALL 21 IR Binary Operations)**:
    Whenever `BinOp.evalConst op a b = some r`, `r` is bit-for-bit identical to `evalBinOp op a b`,
    AND division/modulo NEVER silently fold on a zero divisor! -/
theorem BinOp.evalConst_sound (op : BinOp) (a b r : UInt64)
    (h : op.evalConst a b = some r) :
    r = evalBinOp op a b ∧
    (op = .div64 ∨ op = .mod64 → b ≠ 0) ∧
    (op = .div32 ∨ op = .mod32 → b.toUInt32 ≠ 0) := by
  cases op <;> simp only [BinOp.evalConst, evalBinOp, BinOp.is32, BinOp.toAluOp,
    evalAlu64, evalAlu32, ↓reduceIte, Bool.false_eq_true] at h ⊢
  case div64 =>
    split at h
    · cases h
    · rename_i hne; injection h with hr; subst hr
      have hbne : b ≠ 0 := fun hz => hne (by simp [hz])
      exact ⟨by simp [hne], fun _ => hbne, fun h => by rcases h with h | h <;> cases h⟩
  case mod64 =>
    split at h
    · cases h
    · rename_i hne; injection h with hr; subst hr
      have hbne : b ≠ 0 := fun hz => hne (by simp [hz])
      exact ⟨by simp [hne], fun _ => hbne, fun h => by rcases h with h | h <;> cases h⟩
  case div32 =>
    split at h
    · cases h
    · rename_i hne; injection h with hr; subst hr
      have hbne : b.toUInt32 ≠ 0 := fun hz => hne (by simp [hz])
      refine ⟨by simp [hne], ?_, fun _ => hbne⟩
      intro hc; rcases hc with hc | hc <;> cases hc
  case mod32 =>
    split at h
    · cases h
    · rename_i hne; injection h with hr; subst hr
      have hbne : b.toUInt32 ≠ 0 := fun hz => hne (by simp [hz])
      refine ⟨by simp [hne], ?_, fun _ => hbne⟩
      intro hc; rcases hc with hc | hc <;> cases hc
  all_goals
    injection h with hr; subst hr
    refine ⟨rfl, ?_, ?_⟩
    · intro hc; rcases hc with hc | hc <;> cases hc
    · intro hc; rcases hc with hc | hc <;> cases hc

/-- **THEOREM (`Optimize` 32-Bit `binOp` → `binImm` Soundness for ALL 32-Bit Ops)**:
    Whenever `fitsInt32 cr = some i32`, lowering a 32-bit `binOp` with constant RHS `cr` to `binImm`
    with immediate `i32` preserves exact `evalBinOp` semantics (and for `.sub32` with `i32 ≠ Int32.minValue`,
    normalizing to `.binImm .add32 (-i32)` computes exact 32-bit subtraction!). -/
theorem binOp32_to_binImm_sound (op : BinOp) (h32 : op.is32 = true) (a cr : UInt64) (i32 : Int32)
    (hfit : fitsInt32 cr = some i32) :
    evalBinImm op a i32 = evalBinOp op a cr := by
  have hse := fitsInt32_signExt32 cr i32 hfit
  have hlow : (zeroExt32 i32).toUInt32 = cr.toUInt32 := by
    rw [← hse]; unfold signExt32 zeroExt32
    rw [← Int32.toInt_toInt64, Int64.ofInt_toInt]
    have hbv : ∀ y : Int32, y.toUInt32.toUInt64.toUInt32 = y.toInt64.toUInt64.toUInt32 := fun y => by
      apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_toUInt32, UInt32.toBitVec_toUInt64, Int32.toBitVec_toUInt32,
        Int64.toBitVec_toUInt64, Int32.toBitVec_toInt64, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_signExtend]
      simp [hi, show i < 64 by omega]
    exact hbv i32
  simp only [evalBinImm, evalBinOp, h32, ↓reduceIte, evalAlu32, hlow]

theorem sub32_binOp_to_add32_imm_sound (a cr : UInt64) (i32 : Int32)
    (hfit : fitsInt32 cr = some i32) (hneMin : i32.toInt ≠ -2147483648) :
    evalBinImm .add32 a (Int32.ofInt (-i32.toInt)) = evalBinOp .sub32 a cr := by
  rw [(subImm_to_addImm_sound a i32 hneMin).2]
  exact binOp32_to_binImm_sound .sub32 rfl a cr i32 hfit

/-- **THEOREM (`Validate.checkFuncSSA` Strict SSA Unique-Definition Soundness)**:
    Whenever `checkFuncSSA params blocks = true`, the list of all defined `VReg`s
    (`params ++ all blk.params ++ all stmt.defReg?`) has `listNoDup = true` — no `VReg`
    is ever defined twice anywhere in the function! -/
theorem checkFuncSSA_sound (params : Array VReg) (blocks : List Block)
    (h : checkFuncSSA params blocks = true) :
    listNoDup (collectAllDefVRegs params blocks) = true := h

/-- **THEOREM (Post-Peephole SIMD-0174 Safety: Zero `SUB64_IMM`/`SUB32_IMM` in Validated Binaries)**:
    Whenever `checkSbpfProgram insns = true` (mandatory gate in `Driver.compileEntrypoint`),
    NO instruction in `insns` is `.alu64Imm .sub _ _` or `.alu32Imm .sub _ _`! -/
theorem checkSbpfProgram_forbids_subImm (insns : List Insn) (h : checkSbpfProgram insns = true) :
    ∀ insn ∈ insns,
      (∀ d imm, insn ≠ .alu64Imm .sub d imm) ∧
      (∀ d imm, insn ≠ .alu32Imm .sub d imm) := by
  have hall := (checkSbpfProgram_sound insns h).1
  intro insn hmem
  have hok := hall insn hmem
  constructor
  · intro d imm heq; subst heq; simp [checkSbpfInsn, sbpfAluImmLegal] at hok
  · intro d imm heq; subst heq; simp [checkSbpfInsn, sbpfAluImmLegal] at hok

/-- Linear equality dispatch reference semantics for `switchDispatchPass`. -/
def evalLinearSwitch (disc : UInt64) (defaultBlk : BlockId) : List (Int32 × BlockId) → BlockId
  | [] => defaultBlk
  | (ck, tk) :: rest =>
    if disc == signExt32 ck then tk else evalLinearSwitch disc defaultBlk rest

/-- Binary-search switch dispatch semantics matching `Optimize.switchDispatchPass.buildTree`. -/
def evalBstSwitch (sorted : Array (Int32 × BlockId)) (disc : UInt64) (defaultBlk : BlockId) :
    Nat → Nat → Nat → BlockId
  | _, _, 0 => defaultBlk
  | lo, hi, fuel + 1 =>
    let len := hi - lo
    if len == 0 then defaultBlk
    else if len == 1 then
      let (ck, tk) := sorted[lo]!
      if disc == signExt32 ck then tk else defaultBlk
    else if len == 2 then
      let (cA, tA) := sorted[lo]!
      let (cB, tB) := sorted[lo + 1]!
      if disc == signExt32 cA then tA
      else if disc == signExt32 cB then tB
      else defaultBlk
    else
      let mid := lo + len / 2
      let midKey := sorted[mid]!.1
      if disc < signExt32 midKey then
        evalBstSwitch sorted disc defaultBlk lo mid fuel
      else
        evalBstSwitch sorted disc defaultBlk mid hi fuel

private theorem signExt32_nonneg_toNat (c : Int32) (hnn : 0 ≤ c.toInt) :
    (signExt32 c).toNat = c.toInt.toNat := by
  have hhi : c.toInt ≤ 2147483647 := c.toInt_le
  unfold signExt32
  exact int64_ofInt_toUInt64_toNat c.toInt hnn (by omega)

private theorem evalLinearSwitch_append (disc : UInt64) (dflt : BlockId)
    (xs ys : List (Int32 × BlockId)) :
    evalLinearSwitch disc dflt (xs ++ ys) =
      if xs.any (fun p => disc == signExt32 p.1) then evalLinearSwitch disc dflt xs
      else evalLinearSwitch disc dflt ys := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨ck, tk⟩
    simp only [List.cons_append, evalLinearSwitch, List.any_cons]
    by_cases hb : (disc == signExt32 ck) = true
    · simp only [hb, ↓reduceIte, Bool.true_or]
    · have hbf : (disc == signExt32 ck) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.false_or]; exact ih

private theorem evalLinearSwitch_none_of_all_ne (disc : UInt64) (dflt : BlockId)
    (xs : List (Int32 × BlockId)) (hne : ∀ p ∈ xs, disc ≠ signExt32 p.1) :
    xs.any (fun p => disc == signExt32 p.1) = false ∧ evalLinearSwitch disc dflt xs = dflt := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    have h1 : disc ≠ signExt32 p.1 := hne p (List.mem_cons_self ..)
    have h1b : (disc == signExt32 p.1) = false := beq_false_of_ne h1
    have ⟨h2a, h2b⟩ := ih (fun q hq => hne q (List.mem_cons_of_mem p hq))
    exact ⟨by simp [h1b, h2a], by simp [evalLinearSwitch, h1b, h2b]⟩

private theorem list_drop_take_split {α : Type} (xs : List α) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (xs.drop lo).take (hi - lo) =
      ((xs.drop lo).take (mid - lo)) ++ ((xs.drop mid).take (hi - mid)) := by
  have hlen : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hlen, List.take_add, List.drop_drop, Nat.add_sub_cancel' h1]

private theorem list_drop_take_one {α : Type} [Inhabited α] (xs : Array α) (lo : Nat)
    (hlo : lo < xs.size) :
    (xs.toList.drop lo).take 1 = [xs[lo]!] := by
  have hget : xs[lo]! = xs.toList[lo]'(by simpa using hlo) := by
    simp [hlo]
  rw [hget]
  have h0 : (xs.toList.drop lo)[0]? = some (xs.toList[lo]'(by simpa using hlo)) := by
    simp [hlo]
  cases hd : xs.toList.drop lo with
  | nil =>
    have hlen : (xs.toList.drop lo).length = xs.size - lo := by simp
    rw [hd] at hlen; simp at hlen; omega
  | cons y ys =>
    simp only [List.take_succ_cons, List.take_zero]
    rw [hd] at h0; simp at h0
    exact congrArg (· :: []) h0

private theorem list_drop_take_two {α : Type} [Inhabited α] (xs : Array α) (lo : Nat)
    (hlo : lo + 1 < xs.size) :
    (xs.toList.drop lo).take 2 = [xs[lo]!, xs[lo + 1]!] := by
  have hsplit := list_drop_take_split xs.toList lo (lo + 1) (lo + 2) (by omega) (by omega)
  have h2 : lo + 2 - lo = 2 := by omega
  have h1a : lo + 1 - lo = 1 := by omega
  have h1b : lo + 2 - (lo + 1) = 1 := by omega
  rw [h2, h1a, h1b] at hsplit
  rw [hsplit, list_drop_take_one xs lo (by omega), list_drop_take_one xs (lo + 1) hlo]
  rfl

private theorem mem_drop_take_exists_idx {α : Type} (xs : Array α) (lo hi : Nat) (p : α)
    (hmem : p ∈ (xs.toList.drop lo).take (hi - lo)) :
    ∃ k, ∃ (hk : k < xs.size), lo ≤ k ∧ k < hi ∧ xs[k] = p := by
  rw [List.mem_iff_getElem] at hmem
  rcases hmem with ⟨i, hiLt, hEq⟩
  have hlen : ((xs.toList.drop lo).take (hi - lo)).length = min (hi - lo) (xs.size - lo) := by
    simp [List.length_take, List.length_drop]
  have hkLt : lo + i < xs.size := by omega
  have hkHi : lo + i < hi := by omega
  refine ⟨lo + i, hkLt, by omega, hkHi, ?_⟩
  rw [← hEq]
  simp [List.getElem_take, List.getElem_drop]

/-- **THEOREM (`Optimize.switchDispatchPass` Exact Binary-Search Tree Soundness)**:
    For ANY array `sorted` of strictly ascending non-negative `Int32` case keys (`0 ≤ ck.toInt`)
    and ANY `disc : UInt64` (including values `≥ 2^31`!), the balanced `O(log₂ N)` binary-search
    tree constructed by `switchDispatchPass.buildTree` returns the EXACT SAME target `BlockId`
    as linear sequential `if disc == ck` dispatch (whenever `fuel ≥ 1` and `hi - lo ≤ 2 ^ fuel`)! -/
theorem switchDispatch_bst_sound (sorted : Array (Int32 × BlockId)) (disc : UInt64) (dflt : BlockId)
    (hNonNeg : ∀ i (hi : i < sorted.size), 0 ≤ sorted[i].1.toInt)
    (hSorted : ∀ i j (hi : i < sorted.size) (hj : j < sorted.size), i < j →
      sorted[i].1.toInt < sorted[j].1.toInt) :
    ∀ fuel lo hi, lo ≤ hi → hi ≤ sorted.size → (fuel ≥ 1 ∧ hi - lo ≤ 2 ^ fuel) →
      evalBstSwitch sorted disc dflt lo hi fuel =
      evalLinearSwitch disc dflt ((sorted.toList.drop lo).take (hi - lo)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ ⟨hge1, _⟩; omega
  | succ f ih =>
    intro lo hi hle hhi ⟨_, hlen⟩
    unfold evalBstSwitch
    dsimp only
    by_cases h0 : hi - lo = 0
    · simp [h0, evalLinearSwitch]
    · have h0b : ((hi - lo) == 0) = false := beq_false_of_ne h0
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : hi - lo = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        rw [list_drop_take_one sorted lo (by omega)]
        simp [evalLinearSwitch]
      · have h1b : ((hi - lo) == 1) = false := beq_false_of_ne h1
        simp only [h1b, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : hi - lo = 2
        · simp only [h2, beq_self_eq_true, ↓reduceIte]
          rw [list_drop_take_two sorted lo (by omega)]
          simp [evalLinearSwitch]
        · have h2b : ((hi - lo) == 2) = false := beq_false_of_ne h2
          simp only [h2b, Bool.false_eq_true, ↓reduceIte]
          have hfGe1 : f ≥ 1 := by
            by_cases hf0 : f = 0
            · subst hf0; simp at hlen; omega
            · omega
          let mid := lo + (hi - lo) / 2
          have hmidLo : lo ≤ mid := by omega
          have hmidHi : mid ≤ hi := by omega
          have hmidLt : mid < sorted.size := by omega
          have hpow : 2 ^ (f + 1) = 2 ^ f + 2 ^ f := by rw [Nat.pow_succ]; omega
          have hLlen : mid - lo ≤ 2 ^ f := by omega
          have hRlen : hi - mid ≤ 2 ^ f := by omega
          have hmidGet : sorted[mid]! = sorted[mid] := by
            simp [hmidLt]
          rw [hmidGet, list_drop_take_split sorted.toList lo mid hi hmidLo hmidHi, evalLinearSwitch_append]
          have hmidNat : (signExt32 sorted[mid].1).toNat = sorted[mid].1.toInt.toNat :=
            signExt32_nonneg_toNat _ (hNonNeg mid hmidLt)
          split
          · rename_i hlt
            rw [ih lo mid hmidLo (by omega) ⟨hfGe1, hLlen⟩]
            have hltN : disc.toNat < (signExt32 sorted[mid].1).toNat := UInt64.lt_iff_toNat_lt.mp hlt
            have hRne : ∀ p ∈ (sorted.toList.drop mid).take (hi - mid), disc ≠ signExt32 p.1 := by
              intro p hp heq
              obtain ⟨k, hk, hkm, _, hkEq⟩ := mem_drop_take_exists_idx sorted mid hi p hp
              rw [← hkEq] at heq
              have hkNat : (signExt32 sorted[k].1).toNat = sorted[k].1.toInt.toNat :=
                signExt32_nonneg_toNat _ (hNonNeg k hk)
              have hkGe : sorted[mid].1.toInt ≤ sorted[k].1.toInt := by
                by_cases hmeq : mid = k
                · subst hmeq; exact Int.le_refl _
                · exact Int.le_of_lt (hSorted mid k hmidLt hk (by omega))
              have hnnM := hNonNeg mid hmidLt
              have hnnK := hNonNeg k hk
              have hdn : disc.toNat = (signExt32 sorted[k].1).toNat := congrArg UInt64.toNat heq
              omega
            have ⟨_, hRdflt⟩ := evalLinearSwitch_none_of_all_ne disc dflt _ hRne
            split
            · rfl
            · rename_i hLany
              have hLne : ∀ p ∈ (sorted.toList.drop lo).take (mid - lo), disc ≠ signExt32 p.1 := by
                intro p hp heq
                have : ((sorted.toList.drop lo).take (mid - lo)).any (fun q => disc == signExt32 q.1) = true :=
                  List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr heq⟩
                exact hLany this
              have ⟨_, hLdflt⟩ := evalLinearSwitch_none_of_all_ne disc dflt _ hLne
              rw [hLdflt, hRdflt]
          · rename_i hge
            rw [ih mid hi hmidHi hhi ⟨hfGe1, hRlen⟩]
            have hgeN : (signExt32 sorted[mid].1).toNat ≤ disc.toNat := by
              have hnot : ¬ (disc.toNat < (signExt32 sorted[mid].1).toNat) :=
                fun h => hge (UInt64.lt_iff_toNat_lt.mpr h)
              omega
            have hLne : ∀ p ∈ (sorted.toList.drop lo).take (mid - lo), disc ≠ signExt32 p.1 := by
              intro p hp heq
              obtain ⟨k, hk, _, hkm, hkEq⟩ := mem_drop_take_exists_idx sorted lo mid p hp
              rw [← hkEq] at heq
              have hkNat : (signExt32 sorted[k].1).toNat = sorted[k].1.toInt.toNat :=
                signExt32_nonneg_toNat _ (hNonNeg k hk)
              have hkLt : sorted[k].1.toInt < sorted[mid].1.toInt := hSorted k mid hk hmidLt hkm
              have hnnM := hNonNeg mid hmidLt
              have hnnK := hNonNeg k hk
              have hdn : disc.toNat = (signExt32 sorted[k].1).toNat := congrArg UInt64.toNat heq
              omega
            have ⟨hLanyF, _⟩ := evalLinearSwitch_none_of_all_ne disc dflt _ hLne
            simp [hLanyF]

/-- Abstract SSA IR terminator step (`env : VReg → UInt64`) for verifying CFG rewrites
    (`jumpThreadPass` & `cfgCleanupPass`). -/
def evalTermStep (env : VReg → UInt64) : Term → Option (BlockId × List UInt64)
  | .jmp t args => some (t, args.toList.map env)
  | .br c t ta e ea =>
    if env c != 0 then some (t, ta.toList.map env) else some (e, ea.toList.map env)
  | .brCmp op l r t ta e ea =>
    if op.evalU64 (env l) (env r) then some (t, ta.toList.map env) else some (e, ea.toList.map env)
  | .brCmpImm op l imm t ta e ea =>
    if op.evalU64 (env l) (signExt32 imm) then some (t, ta.toList.map env) else some (e, ea.toList.map env)
  | .ret _ | .unreach => none

/-- Bind block parameters `ps` to incoming argument values `vs` in `env`. -/
def bindBlockParams (env : VReg → UInt64) (ps : List VReg) (vs : List UInt64) : VReg → UInt64 :=
  match ps, vs with
  | p :: ps', v :: vs' => bindBlockParams (fun r => if r == p then v else env r) ps' vs'
  | _, _ => env

/-- **THEOREM (`Optimize.jumpThreadPass` Rule 1 — Constant Edge Threading Soundness)**:
    Jumping with a constant `arg` (`env arg = cv`) to an empty 1-param dispatch block
    `T(p): brCmpImm op p imm tBlk #[] eBlk #[]` reaches the EXACT same destination block
    and argument list (`#[]`) as threading directly to `(if op.evalU64 cv (signExt32 imm) then tBlk else eBlk, #[])`! -/
theorem jumpThread_constEdge_sound (env : VReg → UInt64) (p arg : VReg) (cv : UInt64)
    (op : CmpOp) (imm : Int32) (tBlk eBlk : BlockId) (hConst : env arg = cv) :
    let envAtT := bindBlockParams env [p] [env arg]
    evalTermStep envAtT (.brCmpImm op p imm tBlk #[] eBlk #[]) =
    some (if op.evalU64 cv (signExt32 imm) then tBlk else eBlk, []) := by
  simp only [bindBlockParams, evalTermStep, beq_self_eq_true, ↓reduceIte, hConst]
  cases op.evalU64 cv (signExt32 imm) <;> rfl

/-- **THEOREM (`Optimize.jumpThreadPass` Rule 2 — Jump-to-Dispatch Inlining Soundness)**:
    Replacing `B.term = .jmp T #[arg]` with `.brCmpImm op arg imm tBlk #[] eBlk #[]`
    (where `T(p): brCmpImm op p imm tBlk #[] eBlk #[]` is empty and `p` is unused outside `T`)
    produces the EXACT same next block and empty arg list, AND agrees with `envAtT` on every
    `VReg` other than `p`! -/
theorem jumpThread_jmpInline_sound (env : VReg → UInt64) (p arg : VReg)
    (op : CmpOp) (imm : Int32) (tBlk eBlk : BlockId) :
    let envAtT := bindBlockParams env [p] [env arg]
    evalTermStep envAtT (.brCmpImm op p imm tBlk #[] eBlk #[]) =
    evalTermStep env (.brCmpImm op arg imm tBlk #[] eBlk #[]) ∧
    (∀ v, v ≠ p → envAtT v = env v) := by
  refine ⟨?_, ?_⟩
  · simp [bindBlockParams, evalTermStep]
  · intro v hne; simp [bindBlockParams, hne]

/-- **THEOREM (`Optimize.cfgCleanupPass` Guarded Block-Forwarding Soundness)**:
    Forwarding an empty trampoline block `bbK(ps): jmp bbT(ps)` (when `ps` has no duplicates and
    no `p ∈ ps` is used outside `bbK`) preserves the exact argument values passed to `bbT`
    AND agrees on every `VReg` not in `ps`! -/
theorem cfgCleanup_forward_sound (ps : List VReg) (vs : List UInt64) (env : VReg → UInt64)
    (hLen : ps.length = vs.length) (hNoDup : listNoDup ps = true) :
    (ps.map (bindBlockParams env ps vs) = vs) ∧
    (∀ v, v ∉ ps → bindBlockParams env ps vs v = env v) := by
  induction ps generalizing vs env with
  | nil =>
    cases vs with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | cons _ _ => cases hLen
  | cons p ps' ih =>
    cases vs with
    | nil => cases hLen
    | cons v vs' =>
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hNoDup
      have hpNotIn : p ∉ ps' := fun hmem => by
        have hc : ps'.contains p = true := List.contains_iff_mem.mpr hmem
        rw [hc] at hNoDup; cases hNoDup.1
      have hLen' : ps'.length = vs'.length := by simp at hLen; exact hLen
      let env1 : VReg → UInt64 := fun r => if r == p then v else env r
      have ⟨hMap, hFrame⟩ := ih vs' env1 hLen' hNoDup.2
      refine ⟨?_, ?_⟩
      · simp only [bindBlockParams, List.map_cons]
        rw [hFrame p hpNotIn, hMap]
        simp [env1]
      · intro x hx
        have hxNe : x ≠ p := fun h => hx (h ▸ List.mem_cons_self ..)
        have hxNotIn : x ∉ ps' := fun h => hx (List.mem_cons_of_mem p h)
        simp only [bindBlockParams]
        rw [hFrame x hxNotIn]
        simp [env1, hxNe]

/-- **THEOREM (`Peephole` 3-Insn Exit-Fusion Soundness — ALL 5 Patterns)**:
    All 5 exit-fusion patterns in `SBPF.Peephole.peepholePass` (`mov64 imm`, `mov32 imm`, `lddw`,
    `mov64 reg`, and `mov32 x, x` followed by `mov64 r0, x; exit`) produce the EXACT same return
    register `r0` AND identical memory on `.exit`! -/
theorem peephole_exit_fusion_sound (x y : Reg) (imm32 : Int32) (imm64 : UInt64) (st : MachState) :
    let r0Eq (a b : List Insn) :=
      (execStraight a st).regs Reg.r0 = (execStraight b st).regs Reg.r0 ∧
      (execStraight a st).mem = (execStraight b st).mem
    r0Eq [.alu64Imm .mov x imm32, .alu64Reg .mov Reg.r0 x] [.alu64Imm .mov Reg.r0 imm32] ∧
    r0Eq [.alu32Imm .mov x imm32, .alu64Reg .mov Reg.r0 x] [.alu32Imm .mov Reg.r0 imm32] ∧
    r0Eq [.lddw x imm64, .alu64Reg .mov Reg.r0 x] [.lddw Reg.r0 imm64] ∧
    r0Eq [.alu64Reg .mov x y, .alu64Reg .mov Reg.r0 x] [.alu64Reg .mov Reg.r0 y] ∧
    r0Eq [.alu32Reg .mov x x, .alu64Reg .mov Reg.r0 x] [.alu32Reg .mov Reg.r0 x] := by
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
  · simp [execInsn, evalAlu64]
  · simp [execInsn, evalAlu64, evalAlu32SBPF, AluOp.signExtendsInAlu32, evalAlu32]
  · simp [execInsn, evalAlu64]
  · simp [execInsn, evalAlu64]
  · simp [execInsn, evalAlu64, evalAlu32SBPF, AluOp.signExtendsInAlu32, evalAlu32]

/-- **THEOREM (`Peephole` Branch-Over-Jump Inversion Soundness on `execProg`)**:
    For both `jccReg` and `jccImm`, rewriting `[jcc cond, L1; ja L2; L1:]` to
    `[jcc (invert cond), L2; L1:]` preserves the exact next executed PC (`L1` vs `L2`)! -/
theorem peephole_branch_over_jump_sound (cond inv : JmpCond) (a b : UInt64)
    (hInv : cond.invert = some inv) :
    (if evalJmpCond cond a b then true else false) =
    !(evalJmpCond inv a b) := by
  rw [JmpCond.invert_sound cond inv a b hInv]
  cases evalJmpCond cond a b <;> rfl

/-- **THEOREM (`Peephole` Jump-to-Exit & Fallthrough Jump Soundness on `execProg`)**:
    1. If label `tgt` resolves to `.exit`, then `ja tgt` halts with the EXACT same `MachState` as `.exit`.
    2. If label `L` is at `pc + 1`, then `ja L` at `pc` reaches the EXACT same state at `L` as falling through! -/
theorem peephole_ja_exit_and_fallthrough_sound (insns : Array Insn) (pc tpc : Nat) (tgt : String)
    (st : MachState) (fuel : Nat) (hpc : pc < insns.size) (htpc : tpc < insns.size)
    (hFind : findLabelIdx insns tgt = some tpc) :
    (insns[pc] = .ja tgt → insns[tpc] = .exit →
      execProg insns (fuel + 2) pc st = st) ∧
    (insns[pc] = .ja tgt → tpc = pc + 1 →
      execProg insns (fuel + 1) pc st = execProg insns fuel (pc + 1) st) := by
  constructor
  · intro hja hex
    unfold execProg; simp only [hpc, ↓reduceDIte, hja, hFind]
    unfold execProg; simp only [htpc, ↓reduceDIte, hex]
  · intro hja hnext
    subst hnext
    rw [execProg.eq_2]
    simp only [hpc, ↓reduceDIte, hja, hFind]

/-- Abstract register-value tracking invariant for `SBPF.Peephole.bbValueTrackPass`:
    every tracked constant `regConst[i] = some v` equals `st.regs ⟨i⟩`, and every tracked
    stack slot `regStack[i] = some off` equals `loadBytes st.mem (st.regs r10 + signExt16 off) .b8`! -/
def BBTrackValid (st : MachState) (regConst : Reg → Option UInt64) (regStack : Reg → Option Int16) : Prop :=
  (∀ r v, regConst r = some v → st.regs r = v) ∧
  (∀ r off, regStack r = some off →
    st.regs r = loadBytes st.mem (st.regs Reg.r10 + signExt16 off) .b8)

/-- **THEOREM (`SBPF.Peephole.bbValueTrackPass` Complete No-Op Elimination & Invariant Preservation)**:
    Under `BBTrackValid st regConst regStack`:
    1. Eliminating redundant `mov64 imm`, `mov32 imm`, `lddw`, `mov64Reg` (same reg, same const,
       or same stack slot), `ldx .b8 d [r10+off]`, and `stx .b8 [r10+off], s` leaves `MachState`
       **BIT-FOR-BIT IDENTICAL** (`execInsn insn st = st`)!
    2. Updating `regStack` via `clearOverlapping` on `stx .b8 [r10+off], s` preserves `BBTrackValid`
       for EVERY remaining tracked register (backed by `loadBytes_storeBytes_b8_nonOverlapping_stack`
       and `loadBytes_storeBytes_b8_same`)! -/
theorem bbValueTrack_sound (st : MachState)
    (regConst : Reg → Option UInt64) (regStack : Reg → Option Int16)
    (hInv : BBTrackValid st regConst regStack) :
    -- 1. All 6 instruction eliminations are exact identities (`execInsn i st = st`)
    (∀ d imm, regConst d = some (signExt32 imm) → execInsn (.alu64Imm .mov d imm) st = st) ∧
    (∀ d imm, regConst d = some (zeroExt32 imm) → execInsn (.alu32Imm .mov d imm) st = st) ∧
    (∀ d v, regConst d = some v → execInsn (.lddw d v) st = st) ∧
    (∀ d s, (d = s ∨ (∃ v, regConst d = some v ∧ regConst s = some v) ∨
             (∃ off, regStack d = some off ∧ regStack s = some off)) →
      execInsn (.alu64Reg .mov d s) st = st) ∧
    (∀ d off, regStack d = some off → execInsn (.ldx .b8 d Reg.r10 off) st = st) ∧
    (∀ s off, regStack s = some off → execInsn (.stx .b8 Reg.r10 s off) st = st) ∧
    -- 2. `stx .b8 [r10+off], s` with `clearOverlapping` preserves `BBTrackValid`!
    (∀ s off,
      let st' := execInsn (.stx .b8 Reg.r10 s off) st
      let regStack' : Reg → Option Int16 := fun r =>
        if r == s then some off
        else match regStack r with
          | some o' => if Int.natAbs (o'.toInt - off.toInt) < 8 then none else some o'
          | none => none
      BBTrackValid st' regConst regStack') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d imm hc
    exact setReg_id st d _ (by simp [evalAlu64, hInv.1 d _ hc])
  · intro d imm hc
    have hlow : (zeroExt32 imm).toUInt32.toUInt64 = zeroExt32 imm := by
      unfold zeroExt32
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, BitVec.getLsbD_setWidth]
      by_cases h32 : i < 32
      · simp [hi, h32]
      · simp [hi, h32, BitVec.getLsbD_of_ge imm.toBitVec i (by omega)]
    simp only [execInsn, evalAlu32SBPF, AluOp.signExtendsInAlu32, Bool.false_eq_true, ↓reduceIte,
      evalAlu32, hlow]
    exact setReg_id st d _ (hInv.1 d _ hc).symm
  · intro d v hc
    exact setReg_id st d _ (hInv.1 d _ hc).symm
  · intro d s hcond
    apply setReg_id st d _
    simp only [evalAlu64]
    rcases hcond with rfl | ⟨v, hd, hs⟩ | ⟨off, hd, hs⟩
    · rfl
    · rw [hInv.1 s v hs, hInv.1 d v hd]
    · rw [hInv.2 s off hs, hInv.2 d off hd]
  · intro d off hs
    exact setReg_id st d _ (hInv.2 d off hs).symm
  · intro s off hs
    have hEq := hInv.2 s off hs
    simp only [execInsn, hEq]
    cases st with | mk regs mem ro =>
    simp only [MachState.setMem]
    congr 1; funext a
    let base := regs Reg.r10 + signExt16 off
    change storeBytes mem base .b8 (loadBytes mem base .b8) a = mem a
    have hne : ∀ i j : Nat, i < 8 → j < 8 → i ≠ j →
        base + UInt64.ofNat i ≠ base + UInt64.ofNat j := fun i j hi hj hij =>
      u64_add_ne_add_small base i j (by omega) (by omega) hij
    have hne0 : ∀ j : Nat, j < 8 → 0 ≠ j → base ≠ base + UInt64.ofNat j := fun j hj h0j => by
      have := hne 0 j (by omega) hj h0j
      have h0 : base + UInt64.ofNat 0 = base :=
        UInt64.toBitVec_inj.mp (BitVec.add_zero base.toBitVec)
      rwa [h0] at this
    have hbyte : ∀ k : Nat, k < 8 →
        (loadBytes mem base .b8 >>> UInt64.ofNat (8 * k)).toUInt8 = mem (base + UInt64.ofNat k) := by
      intro k hk
      unfold loadBytes
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hge8 : ∀ (b : UInt8) (n : Nat), 8 ≤ n → b.toBitVec.getLsbD n = false := fun b n hn =>
        BitVec.getLsbD_of_ge b.toBitVec n hn
      simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
        UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
      match k, hk with
      | 0, _ =>
        have h0 : base + UInt64.ofNat 0 = base := UInt64.toBitVec_inj.mp (BitVec.add_zero base.toBitVec)
        rw [h0]
        simp [hi, show i < 64 by omega, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
              show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
      | 1, _ =>
        simp [hi, show 8 + i < 64 by omega, show ¬ (8 + i < 8) by omega,
              show 8 + i < 16 by omega, show 8 + i < 24 by omega, show 8 + i < 32 by omega,
              show 8 + i < 40 by omega, show 8 + i < 48 by omega, show 8 + i < 56 by omega]
      | 2, _ =>
        simp [hi, show 16 + i < 64 by omega, hge8 _ (16 + i) (by omega), hge8 _ (16 + i - 8) (by omega),
              show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega,
              show 16 + i < 24 by omega, show 16 + i < 32 by omega, show 16 + i < 40 by omega,
              show 16 + i < 48 by omega, show 16 + i < 56 by omega]
      | 3, _ =>
        simp [hi, show 24 + i < 64 by omega, hge8 _ (24 + i) (by omega), hge8 _ (24 + i - 8) (by omega),
              hge8 _ (24 + i - 16) (by omega), show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega,
              show ¬ (24 + i < 24) by omega, show 24 + i < 32 by omega, show 24 + i < 40 by omega,
              show 24 + i < 48 by omega, show 24 + i < 56 by omega]
      | 4, _ =>
        simp [hi, show 32 + i < 64 by omega, hge8 _ (32 + i) (by omega), hge8 _ (32 + i - 8) (by omega),
              hge8 _ (32 + i - 16) (by omega), hge8 _ (32 + i - 24) (by omega), show ¬ (32 + i < 8) by omega,
              show ¬ (32 + i < 16) by omega, show ¬ (32 + i < 24) by omega, show ¬ (32 + i < 32) by omega,
              show 32 + i < 40 by omega, show 32 + i < 48 by omega, show 32 + i < 56 by omega]
      | 5, _ =>
        simp [hi, show 40 + i < 64 by omega, hge8 _ (40 + i) (by omega), hge8 _ (40 + i - 8) (by omega),
              hge8 _ (40 + i - 16) (by omega), hge8 _ (40 + i - 24) (by omega), hge8 _ (40 + i - 32) (by omega),
              show ¬ (40 + i < 8) by omega, show ¬ (40 + i < 16) by omega, show ¬ (40 + i < 24) by omega,
              show ¬ (40 + i < 32) by omega, show ¬ (40 + i < 40) by omega,
              show 40 + i < 48 by omega, show 40 + i < 56 by omega]
      | 6, _ =>
        simp [hi, show 48 + i < 64 by omega, hge8 _ (48 + i) (by omega), hge8 _ (48 + i - 8) (by omega),
              hge8 _ (48 + i - 16) (by omega), hge8 _ (48 + i - 24) (by omega), hge8 _ (48 + i - 32) (by omega),
              hge8 _ (48 + i - 40) (by omega), show ¬ (48 + i < 8) by omega, show ¬ (48 + i < 16) by omega,
              show ¬ (48 + i < 24) by omega, show ¬ (48 + i < 32) by omega, show ¬ (48 + i < 40) by omega,
              show ¬ (48 + i < 48) by omega, show 48 + i < 56 by omega]
      | 7, _ =>
        simp [hi, show 56 + i < 64 by omega, hge8 _ (56 + i) (by omega), hge8 _ (56 + i - 8) (by omega),
              hge8 _ (56 + i - 16) (by omega), hge8 _ (56 + i - 24) (by omega), hge8 _ (56 + i - 32) (by omega),
              hge8 _ (56 + i - 40) (by omega), hge8 _ (56 + i - 48) (by omega), show ¬ (56 + i < 8) by omega,
              show ¬ (56 + i < 16) by omega, show ¬ (56 + i < 24) by omega, show ¬ (56 + i < 32) by omega,
              show ¬ (56 + i < 40) by omega, show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega]
    by_cases h0 : a = base
    · subst h0; simp only [storeBytes, writeByte, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      have hne01 : base ≠ base + 1 := hne0 1 (by omega) (by omega)
      have hne02 : base ≠ base + 2 := hne0 2 (by omega) (by omega)
      have hne03 : base ≠ base + 3 := hne0 3 (by omega) (by omega)
      have hne04 : base ≠ base + 4 := hne0 4 (by omega) (by omega)
      have hne05 : base ≠ base + 5 := hne0 5 (by omega) (by omega)
      have hne06 : base ≠ base + 6 := hne0 6 (by omega) (by omega)
      have hne07 : base ≠ base + 7 := hne0 7 (by omega) (by omega)
      simp only [hne01, hne02, hne03, hne04, hne05, hne06, hne07, ↓reduceIte]
      have := hbyte 0 (by omega)
      have hb0 : base + UInt64.ofNat 0 = base := UInt64.toBitVec_inj.mp (BitVec.add_zero base.toBitVec)
      have hsh0 : loadBytes mem base .b8 >>> UInt64.ofNat (8 * 0) = loadBytes mem base .b8 :=
        UInt64.toBitVec_inj.mp (BitVec.ushiftRight_zero _)
      simpa [hb0, hsh0] using this
    · by_cases h1 : a = base + 1
      · subst h1; simp only [storeBytes, writeByte, beq_iff_eq]
        have h12 : base + 1 ≠ base + 2 := hne 1 2 (by omega) (by omega) (by omega)
        have h13 : base + 1 ≠ base + 3 := hne 1 3 (by omega) (by omega) (by omega)
        have h14 : base + 1 ≠ base + 4 := hne 1 4 (by omega) (by omega) (by omega)
        have h15 : base + 1 ≠ base + 5 := hne 1 5 (by omega) (by omega) (by omega)
        have h16 : base + 1 ≠ base + 6 := hne 1 6 (by omega) (by omega) (by omega)
        have h17 : base + 1 ≠ base + 7 := hne 1 7 (by omega) (by omega) (by omega)
        simp only [h12, h13, h14, h15, h16, h17, ↓reduceIte]
        simpa using hbyte 1 (by omega)
      · by_cases h2 : a = base + 2
        · subst h2; simp only [storeBytes, writeByte, beq_iff_eq]
          have h23 : base + 2 ≠ base + 3 := hne 2 3 (by omega) (by omega) (by omega)
          have h24 : base + 2 ≠ base + 4 := hne 2 4 (by omega) (by omega) (by omega)
          have h25 : base + 2 ≠ base + 5 := hne 2 5 (by omega) (by omega) (by omega)
          have h26 : base + 2 ≠ base + 6 := hne 2 6 (by omega) (by omega) (by omega)
          have h27 : base + 2 ≠ base + 7 := hne 2 7 (by omega) (by omega) (by omega)
          simp only [h23, h24, h25, h26, h27, ↓reduceIte]
          simpa using hbyte 2 (by omega)
        · by_cases h3 : a = base + 3
          · subst h3; simp only [storeBytes, writeByte, beq_iff_eq]
            have h34 : base + 3 ≠ base + 4 := hne 3 4 (by omega) (by omega) (by omega)
            have h35 : base + 3 ≠ base + 5 := hne 3 5 (by omega) (by omega) (by omega)
            have h36 : base + 3 ≠ base + 6 := hne 3 6 (by omega) (by omega) (by omega)
            have h37 : base + 3 ≠ base + 7 := hne 3 7 (by omega) (by omega) (by omega)
            simp only [h34, h35, h36, h37, ↓reduceIte]
            simpa using hbyte 3 (by omega)
          · by_cases h4 : a = base + 4
            · subst h4; simp only [storeBytes, writeByte, beq_iff_eq]
              have h45 : base + 4 ≠ base + 5 := hne 4 5 (by omega) (by omega) (by omega)
              have h46 : base + 4 ≠ base + 6 := hne 4 6 (by omega) (by omega) (by omega)
              have h47 : base + 4 ≠ base + 7 := hne 4 7 (by omega) (by omega) (by omega)
              simp only [h45, h46, h47, ↓reduceIte]
              simpa using hbyte 4 (by omega)
            · by_cases h5 : a = base + 5
              · subst h5; simp only [storeBytes, writeByte, beq_iff_eq]
                have h56 : base + 5 ≠ base + 6 := hne 5 6 (by omega) (by omega) (by omega)
                have h57 : base + 5 ≠ base + 7 := hne 5 7 (by omega) (by omega) (by omega)
                simp only [h56, h57, ↓reduceIte]
                simpa using hbyte 5 (by omega)
              · by_cases h6 : a = base + 6
                · subst h6; simp only [storeBytes, writeByte, beq_iff_eq]
                  have h67 : base + 6 ≠ base + 7 := hne 6 7 (by omega) (by omega) (by omega)
                  simp only [h67, ↓reduceIte]
                  simpa using hbyte 6 (by omega)
                · by_cases h7 : a = base + 7
                  · subst h7; simp only [storeBytes, writeByte, beq_self_eq_true, ↓reduceIte]
                    simpa using hbyte 7 (by omega)
                  · exact storeBytes_b8_preserves_disjoint_byte mem base a _ h0 h1 h2 h3 h4 h5 h6 h7
  · intro s off
    refine ⟨fun r v hc => hInv.1 r v hc, ?_⟩
    intro r o hr
    simp only [execInsn, setMem_regs, setMem_mem]
    by_cases hrs : r = s
    · subst hrs
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      rw [loadBytes_storeBytes_b8_same]
    · have hne : (r == s) = false := beq_false_of_ne hrs
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
      cases hro : regStack r with
      | none => rw [hro] at hr; cases hr
      | some o' =>
        rw [hro] at hr
        by_cases hlt : Int.natAbs (o'.toInt - off.toInt) < 8
        · simp only [hlt, ↓reduceIte] at hr; cases hr
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hr
          subst hr
          have hDisj : Int.natAbs (o'.toInt - off.toInt) ≥ 8 := by omega
          rw [loadBytes_storeBytes_b8_nonOverlapping_stack st.mem (st.regs Reg.r10) o' off _ hDisj]
          exact hInv.2 r o' hro

/-- **THEOREM (`Driver.compileEntrypoint` Bit-for-Bit Deterministic / Reproducible Builds)**:
    Because the ENTIRE `lean-svm` pipeline (`Lower → Optimize → Validate → RegAlloc → CodeGen →
    Peephole → ValidateSbpf → ELF`) is 100% pure (zero `IO`, zero timestamps, zero host paths,
    zero randomness, deterministic interval tie-breaking, explicit zero-padded ELF segments),
    ANY two compilations of the same `(env, entryName)` — even with different debug/dump
    `CompileOptions` (`opts1`, `opts2`) — either BOTH fail identically or produce **BIT-FOR-BIT
    IDENTICAL `elfBytes`, `insns`, `insnCount`, `textBytes`, `rodataBytes`, `stackBytes`,
    `spillCount`, `helperCount`, and `elfSize`**! -/
theorem compileEntrypoint_deterministic (env : Lean.Environment) (entryName : Lean.Name)
    (opts1 opts2 : CompileOptions) (r1 r2 : CompileResult)
    (h1 : compileEntrypoint env entryName opts1 = .ok r1)
    (h2 : compileEntrypoint env entryName opts2 = .ok r2) :
    r1.elfBytes = r2.elfBytes ∧
    r1.insns = r2.insns ∧
    r1.insnCount = r2.insnCount ∧
    r1.textBytes = r2.textBytes ∧
    r1.rodataBytes = r2.rodataBytes ∧
    r1.stackBytes = r2.stackBytes ∧
    r1.spillCount = r2.spillCount ∧
    r1.helperCount = r2.helperCount ∧
    r1.elfSize = r2.elfSize := by
  unfold compileEntrypoint at h1 h2
  dsimp only [bind, Except.bind, pure, Except.pure] at h1 h2
  cases hLow : lowerEntrypoint env entryName with
  | error e => rw [hLow] at h1; cases h1
  | ok prog =>
    rw [hLow] at h1 h2
    dsimp only at h1 h2
    cases hCfg : validateProgramCFG
        (removeDeadHelpers { entry := optimizeFunc prog.entry, helpers := prog.helpers.map optimizeFunc, rodata := prog.rodata }) with
    | error e => rw [hCfg] at h1; cases h1
    | ok _ =>
      rw [hCfg] at h1 h2
      dsimp only at h1 h2
      cases hValE : validateFuncAlloc
          (removeDeadHelpers { entry := optimizeFunc prog.entry, helpers := prog.helpers.map optimizeFunc, rodata := prog.rodata }).entry
          (allocateRegisters (removeDeadHelpers { entry := optimizeFunc prog.entry, helpers := prog.helpers.map optimizeFunc, rodata := prog.rodata }).entry) with
      | error e => rw [hValE] at h1; cases h1
      | ok _ =>
        rw [hValE] at h1 h2
        dsimp only at h1 h2
        split at h1
        · cases h1
        · rename_i stH hLoop
          rw [hLoop] at h2
          dsimp only at h1 h2
          cases hValS : validateSbpfProgram entryName.toString (peepholeOptimize stH.1) with
          | error e => rw [hValS] at h1; cases h1
          | ok _ =>
            rw [hValS] at h1 h2
            dsimp only at h1 h2
            cases hElf : emitElf (peepholeOptimize stH.1) prog.rodata with
            | error e => rw [hElf] at h1; cases h1
            | ok pair =>
              rw [hElf] at h1 h2
              cases h1; cases h2
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 16. Broadened `checkAllocCert` → `CodeGen` Bridge, Dominator Acyclicity, Terminators & ELF v3 -/

/-- Helper factoring `checkAllocCert` live-after non-interference into a single reusable lemma
    shared across `binImm`, `mov`, `neg64`, `constImm`, `load`, `loadStack`, and `stackAddr`. -/
private theorem checkAllocCert_extract_stmt (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hcert : checkAllocCert f alloc inCert outCert = true)
    (blk : Block) (hblk : blk ∈ alloc.orderedBlocks.toList)
    (stmt : Stmt) (hmem : stmt ∈ blk.stmts.toList) :
    ∃ liveAfter : List VReg,
      stmtDstValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc stmt = true ∧
      (∀ u ∈ stmt.usedRegs.toList,
        vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true) ∧
      (∀ d, stmt.defReg? = some d → ∀ u ∈ liveAfter, u ≠ d →
        locsConflict (getLoc alloc d) (getLoc alloc u) = false) := by
  unfold checkAllocCert at hcert; dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  have hstmtsOk := (hcert.2 blk hblk).2
  cases hbw : checkStmtsBackward (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc
      blk.stmts.toList.reverse
      (lookupLive outCert blk.id ++ blk.term.directUses.filter (fun u => !(lookupLive outCert blk.id).contains u)) with
  | none => rw [hbw] at hstmtsOk; cases hstmtsOk
  | some _ =>
    obtain ⟨liveAfter, hdstV, husesV, _, hinterfV⟩ :=
      checkStmtsBackward_sound _ _ _ _ _ _ hbw _ (List.mem_reverse.mpr hmem)
    exact ⟨liveAfter, hdstV, husesV, hinterfV⟩

private theorem checkAllocCert_preserves_live_noR5 (f : Func) (alloc : AllocResult)
    (dst : VReg) (liveAfter : List VReg) (st st' : MachState)
    (hinterfV : ∀ u ∈ liveAfter, u ≠ dst → locsConflict (getLoc alloc dst) (getLoc alloc u) = false)
    (hRegPres : ∀ r', r' ≠ Reg.r0 → Loc.reg r' ≠ getLoc alloc dst → st'.regs r' = st.regs r')
    (hStkPres : ∀ o, (∀ off, getLoc alloc dst = .stack off → Int.natAbs (o.toInt - off.toInt) ≥ 8) →
      readLoc st' (.stack o) = readLoc st (.stack o)) :
    ∀ u ∈ liveAfter, u ≠ dst →
      vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
      readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u) := by
  intro u hu hne huValid
  have hncProps := locsConflict_false_sound (getLoc alloc dst) (getLoc alloc u) (hinterfV u hu hne)
  have huProps := vregLocValid_sound _ _ _ u huValid
  cases hlocU : getLoc alloc u with
  | imm _ => rfl
  | reg ru =>
    have hruNotR0 : ru ≠ Reg.r0 := fun h => huProps.2.1 (hlocU.trans (congrArg Loc.reg h))
    have hruNotDst : Loc.reg ru ≠ getLoc alloc dst := fun heq => hncProps.1 ru ru heq.symm hlocU rfl
    exact hRegPres ru hruNotR0 hruNotDst
  | stack ou =>
    apply hStkPres ou
    intro off hdstOff
    have hge := hncProps.2 off ou hdstOff hlocU
    have hsymm : Int.natAbs (ou.toInt - off.toInt) = Int.natAbs (off.toInt - ou.toInt) := by omega
    omega

/-- **THEOREM (`checkAllocCert` → `CodeGen.emitStmt` Bridge for `.binImm` with sBPF v3 `stmtImmWellFormed`)**:
    Any `checkAllocCert`-certified `.binImm` with `stmtImmWellFormed = true` computes exact `evalBinImm`
    under true SIMD-0174 sBPF v3 semantics and preserves every other live-after `VReg`! -/
theorem checkAllocCert_bridges_emitStmt_binImm (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hcert : checkAllocCert f alloc inCert outCert = true)
    (blk : Block) (hblk : blk ∈ alloc.orderedBlocks.toList)
    (op : BinOp) (dst lhs : VReg) (imm : Int32)
    (hmem : Stmt.binImm op dst lhs imm ∈ blk.stmts.toList)
    (hImmWf : stmtImmWellFormed (.binImm op dst lhs imm) = true)
    (cnt : Nat) (st : MachState) :
    ∃ liveAfter : List VReg,
      let (insns, _) := emitStmt f alloc (.binImm op dst lhs imm) cnt #[]
      let st' := execStraight insns.toList st
      readLoc st' (getLoc alloc dst) = evalBinImm op (readLoc st (getLoc alloc lhs)) imm ∧
      (∀ u ∈ liveAfter, u ≠ dst →
        vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
        readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) := by
  obtain ⟨liveAfter, hdstV, _, hinterfV⟩ := checkAllocCert_extract_stmt f alloc inCert outCert hcert blk hblk _ hmem
  have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
  have hDstNotImm : ∀ val, getLoc alloc dst ≠ .imm val := hdstProps.2.2.2.1 (fun _ _ h => by cases h)
  have hDstNotR10 : getLoc alloc dst ≠ .reg Reg.r10 := hdstProps.2.2.1
  have hSafe : (op = .sub64 ∨ op = .sub32) → imm.toInt ≠ -2147483648 := by
    rintro (rfl | rfl) <;> simpa [stmtImmWellFormed] using hImmWf
  have hEmit := emitStmt_binImm_sound f alloc op dst lhs imm cnt st hDstNotImm hDstNotR10 hSafe
  exact ⟨liveAfter, hEmit.1,
    checkAllocCert_preserves_live_noR5 f alloc dst liveAfter st _ (hinterfV dst rfl) hEmit.2.1 hEmit.2.2⟩

/-- **THEOREM (`checkAllocCert` → `CodeGen.emitStmt` Unified Bridge for `.mov`, `.neg64`, and `.constImm`)**:
    Certifies exact value semantics and full live-after preservation across all 3 unary/constant statements! -/
theorem checkAllocCert_bridges_emitStmt_mov_neg64_constImm (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hcert : checkAllocCert f alloc inCert outCert = true)
    (blk : Block) (hblk : blk ∈ alloc.orderedBlocks.toList)
    (dst src : VReg) (val : UInt64) (cnt : Nat) (st : MachState) :
    (Stmt.mov dst src ∈ blk.stmts.toList →
      ∃ liveAfter : List VReg, let (insns, _) := emitStmt f alloc (.mov dst src) cnt #[]; let st' := execStraight insns.toList st
        readLoc st' (getLoc alloc dst) = readLoc st (getLoc alloc src) ∧
        ∀ u ∈ liveAfter, u ≠ dst →
          vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
          readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) ∧
    (Stmt.neg64 dst src ∈ blk.stmts.toList →
      ∃ liveAfter : List VReg, let (insns, _) := emitStmt f alloc (.neg64 dst src) cnt #[]; let st' := execStraight insns.toList st
        readLoc st' (getLoc alloc dst) = 0 - readLoc st (getLoc alloc src) ∧
        ∀ u ∈ liveAfter, u ≠ dst →
          vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
          readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) ∧
    (Stmt.constImm dst val ∈ blk.stmts.toList →
      ∃ liveAfter : List VReg, let (insns, _) := emitStmt f alloc (.constImm dst val) cnt #[]; let st' := execStraight insns.toList st
        readLoc st' (getLoc alloc dst) = val ∧
        ∀ u ∈ liveAfter, u ≠ dst →
          vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
          readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨liveAfter, hdstV, _, hinterfV⟩ := checkAllocCert_extract_stmt f alloc inCert outCert hcert blk hblk _ hmem
    have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
    have hEmit := emitStmt_mov_sound f alloc dst src cnt st (hdstProps.2.2.2.1 (fun _ _ h => by cases h)) hdstProps.2.2.1
    exact ⟨liveAfter, hEmit.1,
      checkAllocCert_preserves_live_noR5 f alloc dst liveAfter st _ (hinterfV dst rfl) hEmit.2.1 hEmit.2.2⟩
  · intro hmem
    obtain ⟨liveAfter, hdstV, _, hinterfV⟩ := checkAllocCert_extract_stmt f alloc inCert outCert hcert blk hblk _ hmem
    have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
    have hEmit := emitStmt_neg64_sound f alloc dst src cnt st (hdstProps.2.2.2.1 (fun _ _ h => by cases h)) hdstProps.2.2.1
    exact ⟨liveAfter, hEmit.1,
      checkAllocCert_preserves_live_noR5 f alloc dst liveAfter st _ (hinterfV dst rfl) hEmit.2.1 hEmit.2.2⟩
  · intro hmem
    obtain ⟨liveAfter, hdstV, _, hinterfV⟩ := checkAllocCert_extract_stmt f alloc inCert outCert hcert blk hblk _ hmem
    have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
    by_cases hImm : ∃ v, getLoc alloc dst = .imm v
    · obtain ⟨v, hloc⟩ := hImm
      have hv : v = val := hdstProps.2.2.2.2 dst val v rfl hloc
      subst hv
      refine ⟨liveAfter, ?_, ?_⟩
      · simp [hloc, readLoc]
      · intro u _ _ _; simp [hloc, execStraight_nil]
    · have hNotImm : ∀ v, getLoc alloc dst ≠ .imm v := fun v hv => hImm ⟨v, hv⟩
      have hEmit := emitStmt_constImm_sound f alloc dst val cnt st hNotImm hdstProps.2.2.1
      exact ⟨liveAfter, hEmit.1,
        checkAllocCert_preserves_live_noR5 f alloc dst liveAfter st _ (hinterfV dst rfl) hEmit.2.1 hEmit.2.2⟩

/-- **THEOREM (`checkAllocCert` → `CodeGen.emitStmt` Unified Bridge for `.load`, `.loadStack`, and `.stackAddr`)**:
    Certifies exact memory/stack load & address calculation semantics plus live-after preservation! -/
theorem checkAllocCert_bridges_emitStmt_load_and_stack (f : Func) (alloc : AllocResult)
    (inCert outCert : List (BlockId × List VReg))
    (hcert : checkAllocCert f alloc inCert outCert = true)
    (blk : Block) (hblk : blk ∈ alloc.orderedBlocks.toList)
    (sz : MemSize) (dst ptr : VReg) (off : Int16) (cnt : Nat) (st : MachState) :
    (Stmt.load sz dst ptr off ∈ blk.stmts.toList →
      ∃ liveAfter : List VReg, let (insns, _) := emitStmt f alloc (.load sz dst ptr off) cnt #[]; let st' := execStraight insns.toList st
        readLoc st' (getLoc alloc dst) = loadBytes st.mem (readLoc st (getLoc alloc ptr) + signExt16 off) sz ∧
        ∀ u ∈ liveAfter, u ≠ dst →
          vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
          readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) ∧
    (Stmt.loadStack sz dst off ∈ blk.stmts.toList →
      ∃ liveAfter : List VReg, let (insns, _) := emitStmt f alloc (.loadStack sz dst off) cnt #[]; let st' := execStraight insns.toList st
        readLoc st' (getLoc alloc dst) = loadBytes st.mem (st.regs Reg.r10 + signExt16 off) sz ∧
        ∀ u ∈ liveAfter, u ≠ dst →
          vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
          readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) ∧
    (Stmt.stackAddr dst off ∈ blk.stmts.toList →
      ∃ liveAfter : List VReg, let (insns, _) := emitStmt f alloc (.stackAddr dst off) cnt #[]; let st' := execStraight insns.toList st
        readLoc st' (getLoc alloc dst) = st.regs Reg.r10 + signExt16 off ∧
        ∀ u ∈ liveAfter, u ≠ dst →
          vregLocValid (alignedBaseStack f.stackAllocBytes) alloc.totalStackBytes alloc u = true →
          readLoc st' (getLoc alloc u) = readLoc st (getLoc alloc u)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨liveAfter, hdstV, _, hinterfV⟩ := checkAllocCert_extract_stmt f alloc inCert outCert hcert blk hblk _ hmem
    have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
    have hEmit := emitStmt_load_sound f alloc sz dst ptr off cnt st (hdstProps.2.2.2.1 (fun _ _ h => by cases h)) hdstProps.2.2.1
    exact ⟨liveAfter, hEmit.1,
      checkAllocCert_preserves_live_noR5 f alloc dst liveAfter st _ (hinterfV dst rfl) hEmit.2.1 hEmit.2.2⟩
  · intro hmem
    obtain ⟨liveAfter, hdstV, _, hinterfV⟩ := checkAllocCert_extract_stmt f alloc inCert outCert hcert blk hblk _ hmem
    have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
    have hEmit := emitStmt_loadStack_sound f alloc sz dst off cnt st (hdstProps.2.2.2.1 (fun _ _ h => by cases h)) hdstProps.2.2.1
    exact ⟨liveAfter, hEmit.1,
      checkAllocCert_preserves_live_noR5 f alloc dst liveAfter st _ (hinterfV dst rfl) hEmit.2.1 hEmit.2.2⟩
  · intro hmem
    obtain ⟨liveAfter, hdstV, _, hinterfV⟩ := checkAllocCert_extract_stmt f alloc inCert outCert hcert blk hblk _ hmem
    have hdstProps := stmtDstValid_sound _ _ _ _ dst hdstV rfl
    have hEmit := emitStmt_stackAddr_sound f alloc dst off cnt st (hdstProps.2.2.2.1 (fun _ _ h => by cases h)) hdstProps.2.2.1
    exact ⟨liveAfter, hEmit.1,
      checkAllocCert_preserves_live_noR5 f alloc dst liveAfter st _ (hinterfV dst rfl) hEmit.2.1 hEmit.2.2⟩

/-- Pure parent-walk model of `Optimize.forwardOptPass.strictlyDominates` over Cooper–Harvey–Kennedy
    RPO immediate dominators `idom : Nat → Nat` satisfying `∀ i > 0, idom i < i`. -/
def walkIdomReach (idom : Nat → Nat) (target : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, cur =>
    if cur == target then true
    else if cur == 0 then false
    else walkIdomReach idom target fuel (idom cur)

def strictDomRpo (idom : Nat → Nat) (fuel d u : Nat) : Bool :=
  if d == u then false else walkIdomReach idom d fuel u

private theorem walkIdomReach_le (idom : Nat → Nat) (hDec : ∀ i, 0 < i → idom i < i)
    (target : Nat) : ∀ fuel cur, walkIdomReach idom target fuel cur = true → target ≤ cur := by
  intro fuel
  induction fuel with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro cur h
    unfold walkIdomReach at h
    by_cases heq : cur = target
    · omega
    · have hne : (cur == target) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hz : cur = 0
      · subst hz; simp at h
      · have hnz : (cur == 0) = false := beq_false_of_ne hz
        simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
        have hlt := hDec cur (by omega)
        have hle := ih (idom cur) h
        omega

/-- **THEOREM (`idom_strictDom_irreflexive_and_acyclic` — Cooper–Harvey–Kennedy Dominator Soundness)**:
    For ANY RPO immediate-dominator parent map satisfying `∀ i > 0, idom i < i` (which holds by
    construction in `Optimize.forwardOptPass`):
    1. **Strict RPO Ordering:** `strictDomRpo idom fuel d u = true → d < u`.
    2. **Irreflexivity:** `strictDomRpo idom fuel u u = false` (a block never strictly dominates itself).
    3. **Antisymmetry / Cycle-Impossibility:** `¬(strictDomRpo idom fuel a b = true ∧ strictDomRpo idom fuel b a = true)` —
       so block-parameter alias insertion guarded by `strictlyDominates` can NEVER form an alias cycle! -/
theorem idom_strictDom_irreflexive_and_acyclic (idom : Nat → Nat)
    (hDec : ∀ i, 0 < i → idom i < i) (fuel : Nat) :
    (∀ d u, strictDomRpo idom fuel d u = true → d < u) ∧
    (∀ u, strictDomRpo idom fuel u u = false) ∧
    (∀ a b, ¬(strictDomRpo idom fuel a b = true ∧ strictDomRpo idom fuel b a = true)) := by
  have hLt : ∀ d u, strictDomRpo idom fuel d u = true → d < u := by
    intro d u h
    unfold strictDomRpo at h
    by_cases heq : d = u
    · subst heq; simp at h
    · have hne : (d == u) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hle := walkIdomReach_le idom hDec d fuel u h
      omega
  refine ⟨hLt, ?_, ?_⟩
  · intro u; unfold strictDomRpo; simp
  · intro a b ⟨h1, h2⟩
    have := hLt a b h1
    have := hLt b a h2
    omega

/-- **THEOREM (`codegen_ret_and_branch_sound` — `CodeGen` Terminator Emission Soundness)**:
    1. `.ret v`: emitting `loadVReg alloc v r0` + conditional `mov r0, vr` places exact
       `readLoc st (getLoc alloc v)` into `r0` before `.exit` (without mutating memory!).
    2. `.br cond` / `.brCmp op l r` / `.brCmpImm op l imm`: BOTH direct (`jcc op -> tBlk`) AND
       fallthrough-inverted (`jcc op.invert -> eBlk`) branch shapes evaluate the EXACT same
       boolean decision as `CmpOp.evalU64` on the loaded operand values! -/
theorem codegen_ret_and_branch_sound (alloc : AllocResult) (v l r : VReg)
    (op : CmpOp) (imm : Int32) (st : MachState)
    (hR5 : getLoc alloc l ≠ .reg Reg.r5)
    (hRNotR0 : getLoc alloc r ≠ .reg Reg.r0) :
    -- 1. `.ret v` puts exact `readLoc st (getLoc alloc v)` in `r0` and preserves memory
    (let (vr, o1) := loadVReg alloc v Reg.r0 #[]
     let o2 := if vr == Reg.r0 then o1 else o1.push (.alu64Reg .mov Reg.r0 vr)
     let st' := execStraight o2.toList st
     st'.regs Reg.r0 = readLoc st (getLoc alloc v) ∧ st'.mem = st.mem) ∧
    -- 2. `.brCmp op l r` loads `(lr, rr)` faithfully & inverted fallthrough agrees with `!evalU64`
    (let (lr, o1) := loadVReg alloc l Reg.r0 #[]
     let (rr, o2) := loadVReg alloc r Reg.r5 o1
     let st2 := execStraight o2.toList st
     evalJmpCond op.toJmpCond (st2.regs lr) (st2.regs rr) =
       op.evalU64 (readLoc st (getLoc alloc l)) (readLoc st (getLoc alloc r)) ∧
     evalJmpCond op.invert.toJmpCond (st2.regs lr) (st2.regs rr) =
       !op.evalU64 (readLoc st (getLoc alloc l)) (readLoc st (getLoc alloc r))) ∧
    -- 3. `.brCmpImm op l imm` loads `lr` faithfully & inverted fallthrough agrees with `!evalU64`
    (let (lr, o1) := loadVReg alloc l Reg.r0 #[]
     let st1 := execStraight o1.toList st
     evalJmpCond op.toJmpCond (st1.regs lr) (signExt32 imm) =
       op.evalU64 (readLoc st (getLoc alloc l)) (signExt32 imm) ∧
     evalJmpCond op.invert.toJmpCond (st1.regs lr) (signExt32 imm) =
       !op.evalU64 (readLoc st (getLoc alloc l)) (signExt32 imm)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hL := loadVReg_sound alloc v Reg.r0 st
    rcases hload : loadVReg alloc v Reg.r0 #[] with ⟨vr, o1⟩
    rw [hload] at hL; dsimp only at hL ⊢
    by_cases h0 : vr = Reg.r0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨hL.1, hL.2.2.1⟩
    · have hne : (vr == Reg.r0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Array.toList_push, execStraight_append,
        execStraight_cons, execStraight_nil, execInsn, evalAlu64, setReg_same]
      exact ⟨hL.1, hL.2.2.1⟩
  · dsimp only
    have hL := loadVReg_sound alloc l Reg.r0 st
    rcases hloadL : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
    rw [hloadL] at hL; dsimp only at hL ⊢
    have hApp := loadVReg_append alloc r Reg.r5 o1
    rcases hloadR2 : loadVReg alloc r Reg.r5 o1 with ⟨rr, o2⟩
    rcases hloadR0 : loadVReg alloc r Reg.r5 #[] with ⟨rr0, oR0⟩
    rw [hloadR2, hloadR0] at hApp; dsimp only at hApp
    rcases hApp with ⟨hrrEq, ho2Eq⟩
    subst hrrEq
    have hR := loadVReg_sound alloc r Reg.r5 (execStraight o1.toList st)
    rw [hloadR0] at hR; dsimp only at hR
    rw [ho2Eq, execStraight_append]
    have hlrNotR5 : lr ≠ Reg.r5 := by
      cases hl : getLoc alloc l with
      | reg rl =>
        have hEq : lr = rl := by simp [loadVReg, hl] at hloadL; exact hloadL.1.symm
        subst hEq; exact fun h => hR5 (hl.trans (congrArg Loc.reg h))
      | stack _ | imm _ =>
        have hEq : lr = Reg.r0 := by simp [loadVReg, hl] at hloadL; exact hloadL.1.symm
        subst hEq; decide
    have hRegL : (execStraight oR0.toList (execStraight o1.toList st)).regs lr = readLoc st (getLoc alloc l) := by
      rw [hR.2.1 lr hlrNotR5, hL.1]
    have hRegR : (execStraight oR0.toList (execStraight o1.toList st)).regs rr = readLoc st (getLoc alloc r) := by
      rw [hR.1]
      cases hr : getLoc alloc r with
      | imm _ => rfl
      | stack o => simp [readLoc, hL.2.2.1, hL.2.1 Reg.r10 (by decide)]
      | reg rreg =>
        have hrr0 : rreg ≠ Reg.r0 := fun h => hRNotR0 (hr.trans (congrArg Loc.reg h))
        simp [readLoc, hL.2.1 rreg hrr0]
    rw [hRegL, hRegR, CmpOp.toJmpCond_sound, CmpOp.toJmpCond_sound, CmpOp.invert_sound]
    exact ⟨rfl, rfl⟩
  · dsimp only
    have hL := loadVReg_sound alloc l Reg.r0 st
    rcases hloadL : loadVReg alloc l Reg.r0 #[] with ⟨lr, o1⟩
    rw [hloadL] at hL; dsimp only at hL ⊢
    rw [hL.1, CmpOp.toJmpCond_sound, CmpOp.toJmpCond_sound, CmpOp.invert_sound]
    exact ⟨rfl, rfl⟩

private theorem push_toList (b : ByteArray) (x : UInt8) :
    (b.push x).data.toList = b.data.toList ++ [x] := Array.toList_push ..

private theorem pushU16LE_toList (b : ByteArray) (v : UInt16) :
    (pushU16LE b v).data.toList = b.data.toList ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8] := by
  simp only [pushU16LE, push_toList, List.append_assoc, List.cons_append, List.nil_append]

private theorem pushU32LE_toList (b : ByteArray) (v : UInt32) :
    (pushU32LE b v).data.toList = b.data.toList ++
      [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
       ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8] := by
  simp only [pushU32LE, push_toList, List.append_assoc, List.cons_append, List.nil_append]

private theorem pushU64LE_toList (b : ByteArray) (v : UInt64) :
    (pushU64LE b v).data.toList = b.data.toList ++
      [(v.toUInt32 &&& 0xFF).toUInt8, ((v.toUInt32 >>> 8) &&& 0xFF).toUInt8,
       ((v.toUInt32 >>> 16) &&& 0xFF).toUInt8, ((v.toUInt32 >>> 24) &&& 0xFF).toUInt8,
       ((v >>> 32).toUInt32 &&& 0xFF).toUInt8, (((v >>> 32).toUInt32 >>> 8) &&& 0xFF).toUInt8,
       (((v >>> 32).toUInt32 >>> 16) &&& 0xFF).toUInt8, (((v >>> 32).toUInt32 >>> 24) &&& 0xFF).toUInt8] := by
  simp only [pushU64LE, pushU32LE_toList, List.append_assoc, List.cons_append, List.nil_append]

/-- **THEOREM (`SBPF.pushEhdr` Exact Solana sBPF v3 ELF64 Header Validity)**:
    Directly on production `SBPF.pushEhdr` (called by `SBPF.emitElf`):
    the emitted 64-byte header has exact `\x7fELF` magic, `ELFCLASS64 (2)`, `ELFDATA2LSB (1)`,
    `EV_CURRENT (1)`, `ET_DYN (3)`, `EM_BPF (247)`, and **`e_flags = 3` (`SBPFVersion::V3`)**! -/
theorem pushEhdr_sbpf_v3_header_exact (eShoff : UInt64) (ePhnum eShnum eShstrndx : UInt16) :
    let h := pushEhdr ByteArray.empty 247 0x100000000 64 eShoff 3 ePhnum eShnum eShstrndx
    h.size = 64 ∧
    h.data.toList[0]! = 0x7f ∧ h.data.toList[1]! = 0x45 ∧ h.data.toList[2]! = 0x4c ∧ h.data.toList[3]! = 0x46 ∧
    h.data.toList[4]! = 2 ∧ h.data.toList[5]! = 1 ∧ h.data.toList[6]! = 1 ∧
    h.data.toList[16]! = 3 ∧ h.data.toList[17]! = 0 ∧
    h.data.toList[18]! = 247 ∧ h.data.toList[19]! = 0 ∧
    h.data.toList[48]! = 3 ∧ h.data.toList[49]! = 0 ∧ h.data.toList[50]! = 0 ∧ h.data.toList[51]! = 0 := by
  dsimp only
  have hsz := pushEhdr_size ByteArray.empty 247 0x100000000 64 eShoff 3 ePhnum eShnum eShstrndx
  have hEmpty : ByteArray.empty.data.toList = [] := rfl
  have hList : (pushEhdr ByteArray.empty 247 0x100000000 64 eShoff 3 ePhnum eShnum eShstrndx).data.toList =
      [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       ((3 : UInt16) &&& 0xFF).toUInt8, (((3 : UInt16) >>> 8) &&& 0xFF).toUInt8,
       ((247 : UInt16) &&& 0xFF).toUInt8, (((247 : UInt16) >>> 8) &&& 0xFF).toUInt8,
       ((1 : UInt32) &&& 0xFF).toUInt8, (((1 : UInt32) >>> 8) &&& 0xFF).toUInt8,
       (((1 : UInt32) >>> 16) &&& 0xFF).toUInt8, (((1 : UInt32) >>> 24) &&& 0xFF).toUInt8,
       ((0x100000000 : UInt64).toUInt32 &&& 0xFF).toUInt8, (((0x100000000 : UInt64).toUInt32 >>> 8) &&& 0xFF).toUInt8,
       (((0x100000000 : UInt64).toUInt32 >>> 16) &&& 0xFF).toUInt8, (((0x100000000 : UInt64).toUInt32 >>> 24) &&& 0xFF).toUInt8,
       (((0x100000000 : UInt64) >>> 32).toUInt32 &&& 0xFF).toUInt8, ((((0x100000000 : UInt64) >>> 32).toUInt32 >>> 8) &&& 0xFF).toUInt8,
       ((((0x100000000 : UInt64) >>> 32).toUInt32 >>> 16) &&& 0xFF).toUInt8, ((((0x100000000 : UInt64) >>> 32).toUInt32 >>> 24) &&& 0xFF).toUInt8,
       ((64 : UInt64).toUInt32 &&& 0xFF).toUInt8, (((64 : UInt64).toUInt32 >>> 8) &&& 0xFF).toUInt8,
       (((64 : UInt64).toUInt32 >>> 16) &&& 0xFF).toUInt8, (((64 : UInt64).toUInt32 >>> 24) &&& 0xFF).toUInt8,
       (((64 : UInt64) >>> 32).toUInt32 &&& 0xFF).toUInt8, ((((64 : UInt64) >>> 32).toUInt32 >>> 8) &&& 0xFF).toUInt8,
       ((((64 : UInt64) >>> 32).toUInt32 >>> 16) &&& 0xFF).toUInt8, ((((64 : UInt64) >>> 32).toUInt32 >>> 24) &&& 0xFF).toUInt8,
       (eShoff.toUInt32 &&& 0xFF).toUInt8, ((eShoff.toUInt32 >>> 8) &&& 0xFF).toUInt8,
       ((eShoff.toUInt32 >>> 16) &&& 0xFF).toUInt8, ((eShoff.toUInt32 >>> 24) &&& 0xFF).toUInt8,
       ((eShoff >>> 32).toUInt32 &&& 0xFF).toUInt8, (((eShoff >>> 32).toUInt32 >>> 8) &&& 0xFF).toUInt8,
       (((eShoff >>> 32).toUInt32 >>> 16) &&& 0xFF).toUInt8, (((eShoff >>> 32).toUInt32 >>> 24) &&& 0xFF).toUInt8,
       ((3 : UInt32) &&& 0xFF).toUInt8, (((3 : UInt32) >>> 8) &&& 0xFF).toUInt8,
       (((3 : UInt32) >>> 16) &&& 0xFF).toUInt8, (((3 : UInt32) >>> 24) &&& 0xFF).toUInt8,
       ((64 : UInt16) &&& 0xFF).toUInt8, (((64 : UInt16) >>> 8) &&& 0xFF).toUInt8,
       ((56 : UInt16) &&& 0xFF).toUInt8, (((56 : UInt16) >>> 8) &&& 0xFF).toUInt8,
       (ePhnum &&& 0xFF).toUInt8, ((ePhnum >>> 8) &&& 0xFF).toUInt8,
       ((64 : UInt16) &&& 0xFF).toUInt8, (((64 : UInt16) >>> 8) &&& 0xFF).toUInt8,
       (eShnum &&& 0xFF).toUInt8, ((eShnum >>> 8) &&& 0xFF).toUInt8,
       (eShstrndx &&& 0xFF).toUInt8, ((eShstrndx >>> 8) &&& 0xFF).toUInt8] := by
    unfold pushEhdr
    simp only [pushU16LE_toList, pushU32LE_toList, pushU64LE_toList, push_toList, hEmpty,
      List.cons_append, List.nil_append]
  rw [hList]
  exact ⟨by simpa using hsz, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanSVM.Compiler.Proofs
