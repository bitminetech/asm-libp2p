import Models.DecayRISCV64
import Reference.Decay

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM

def registerResult (op : rop) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .ADD => a + b
  | .SUB => a - b
  | .SLT => zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b))
  | .SLTU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b))
  | .AND => a &&& b
  | .OR => a ||| b
  | .XOR => a ^^^ b
  | .SLL => Sail.shift_bits_left a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRL => Sail.shift_bits_right a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRA => shift_bits_right_arith a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)

def immediateResult (op : iop) (a : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  let b := sign_extend (m := 64) imm
  match op with
  | .ADDI => a + b
  | .SLTI => zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b))
  | .SLTIU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b))
  | .ANDI => a &&& b
  | .ORI => a ||| b
  | .XORI => a ^^^ b

def shiftResult (op : sop) (a : BitVec 64) (imm : BitVec 6) : BitVec 64 :=
  match op with
  | .SLLI => Sail.shift_bits_left a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRLI => Sail.shift_bits_right a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRAI => shift_bits_right_arith a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)

def branchTaken (op : bop) (a b : BitVec 64) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BLT => zopz0zI_s a b
  | .BGE => zopz0zKzJ_s a b
  | .BLTU => zopz0zI_u a b
  | .BGEU => zopz0zKzJ_u a b

structure ScalarState where
  regs : regidx → Word
  readWord : Word → Word
  store : Option (Word × Word) := none
  flags : BitVec 5 := 0

def ScalarState.read (s : ScalarState) (r : regidx) : Word :=
  if r == zreg then 0 else s.regs r

def ScalarState.write (s : ScalarState) (r : regidx) (value : Word) : ScalarState :=
  { s with regs := fun q => if r == q then value else s.regs q }

inductive StepTarget where
  | offset (offset : Nat)
  | link (address : Word)

def scalarStep (site : Site) (s : ScalarState) : Option (StepTarget × ScalarState) :=
  let fall := site.offset + site.encoding.width
  let advance := fun t => some (.offset fall, t)
  match site.scalar with
  | .RTYPE (rhs, lhs, dst, op) =>
    advance (s.write dst (registerResult op (s.read lhs) (s.read rhs)))
  | .ITYPE (imm, src, dst, op) => advance (s.write dst (immediateResult op (s.read src) imm))
  | .SHIFTIOP (imm, src, dst, op) => advance (s.write dst (shiftResult op (s.read src) imm))
  | .UTYPE (imm, dst, .LUI) => advance (s.write dst (sign_extend (m := 64) (imm ++ 0#12)))
  | .MUL (rhs, lhs, dst, op) =>
    match op.result_part, op.signed_rs1, op.signed_rs2 with
    | .High, .Unsigned, .Unsigned =>
      advance (s.write dst (BitVec.ofNat 64 ((s.read lhs).toNat * (s.read rhs).toNat / 2^64)))
    | .Low, .Signed, .Signed => advance (s.write dst (s.read lhs * s.read rhs))
    | _, _, _ => none
  | .BTYPE (imm, rhs, lhs, op) =>
    some (.offset (if branchTaken op (s.read lhs) (s.read rhs) then
      (Int.ofNat site.offset + imm.toInt).toNat else fall), s)
  | .JAL (imm, dst) =>
    if dst == zreg then some (.offset (Int.ofNat site.offset + imm.toInt).toNat, s) else none
  | .LOAD (imm, src, dst, false, 8) =>
    if imm = 0 then advance (s.write dst (s.readWord (s.read src))) else none
  | .STORE (imm, src, dst, 8) =>
    if imm = 0 then advance { s with store := some (s.read dst, s.read src) } else none
  | .CSRReg (selector, src, dst, .CSRRS) =>
    if selector = 1#12 ∧ dst == zreg then
      advance { s with flags := s.flags ||| (s.read src).setWidth 5 }
    else none
  | .JALR (imm, src, dst) =>
    if imm = 0 ∧ dst == zreg then some (.link (s.read src &&& ~~~1#64), s)
    else none
  | _ => none

def runScalar (program : List Site) (remaining offset : Nat) (s : ScalarState) :
    Option (List Nat × Word × ScalarState) :=
  match remaining with
  | 0 => none
  | remaining + 1 => do
    let site ← program.find? fun site => site.offset == offset
    let (target, after) ← scalarStep site s
    match target with
    | .offset next =>
      let (path, back, final) ← runScalar program remaining next after
      pure (site.offset :: path, back, final)
    | .link back => pure ([site.offset], back, after)

def runUntil (program : List Site) (stop : Nat) (remaining offset : Nat) (s : ScalarState) :
    Option (List Nat × ScalarState) :=
  if offset = stop then some ([], s)
  else match remaining with
  | 0 => none
  | remaining + 1 => do
    let site ← program.find? fun site => site.offset == offset
    let (target, after) ← scalarStep site s
    match target with
    | .offset next =>
      let (path, final) ← runUntil program stop remaining next after
      pure (site.offset :: path, final)
    | .link _ => none

def physicalReg (index : Nat) : {r : Register // RegisterType r = Word} :=
  match index with
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

def projectReg (s : Machine) : regidx → Option Word
  | .Regidx index =>
    if index = 0#5 then some 0 else
      let ref := physicalReg index.toNat
      (s.regs.get? ref.1).map (cast ref.2)

end Libp2p.Decay.RISCV64
