import LeanRV64D.InstsEnd
import LeanRV64D.Fetch

noncomputable section

namespace Libp2p.YamuxHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource

/-- A single architectural register update in the pinned sequential model. -/
def put (s : Machine) (r : Register) (v : RegisterType r) : Machine :=
  { s with regs := s.regs.insert r v }

inductive Encoding where
  | compressed (word : BitVec 16)
  | base (word : BitVec 32)
  deriving DecidableEq

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

private def wordBytes {w : Nat} (word : BitVec w) (size : Nat) : List (BitVec 8) :=
  (List.range size).map (fun i => (word >>> (8 * i)).setWidth 8)

def Encoding.bytes : Encoding → List (BitVec 8)
  | .compressed word => wordBytes word 2
  | .base word => wordBytes word 4

def Encoding.decode : Encoding → SailM instruction
  | .compressed word => encdec_compressed_backwards word
  | .base word => encdec_backwards word

/-- Read the next little-endian instruction encoding from the mapped byte extent.
Sail's width classifier selects compressed or 32-bit decoding. -/
def encodingAt (bytes : List (BitVec 8)) (offset : Nat) : Option Encoding := do
  let lo := (← bytes[offset + 1]?) ++ (← bytes[offset]?)
  if isRVC lo then
    return .compressed lo
  else
    return .base ((← bytes[offset + 3]?) ++ (← bytes[offset + 2]?) ++ lo)

def decodeAt (bytes : List (BitVec 8)) (offset : Nat) (m : Machine) :
    Option (Nat × EStateM.Result (Sail.Error exception) Machine instruction) :=
  (encodingAt bytes offset).map (fun i => (i.width, i.decode.run m))

structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction
  scalar : instruction

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Candidate object instruction sites; linked artifact binding remains separate. -/
def sites : List Site :=
  [   ⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x0005b303, .LOAD (0, r 11, r 6, false, 8), .LOAD (0, r 11, r 6, false, 8)⟩,
   ⟨8, .base 0x00063383, .LOAD (0, r 12, r 7, false, 8), .LOAD (0, r 12, r 7, false, 8)⟩,
   ⟨12, .base 0x0006be03, .LOAD (0, r 13, r 28, false, 8), .LOAD (0, r 13, r 28, false, 8)⟩,
   ⟨16, .base 0x00070023, .STORE (0, r 0, r 14, 1), .STORE (0, r 0, r 14, 1)⟩,
   ⟨20, .base 0x005700a3, .STORE (1, r 5, r 14, 1), .STORE (1, r 5, r 14, 1)⟩,
   ⟨24, .base 0x00835e93, .SHIFTIOP (8, r 6, r 29, .SRLI), .SHIFTIOP (8, r 6, r 29, .SRLI)⟩,
   ⟨28, .base 0x01d70123, .STORE (2, r 29, r 14, 1), .STORE (2, r 29, r 14, 1)⟩,
   ⟨32, .base 0x006701a3, .STORE (3, r 6, r 14, 1), .STORE (3, r 6, r 14, 1)⟩,
   ⟨36, .base 0x0183de93, .SHIFTIOP (24, r 7, r 29, .SRLI), .SHIFTIOP (24, r 7, r 29, .SRLI)⟩,
   ⟨40, .base 0x01d70223, .STORE (4, r 29, r 14, 1), .STORE (4, r 29, r 14, 1)⟩,
   ⟨44, .base 0x0103de93, .SHIFTIOP (16, r 7, r 29, .SRLI), .SHIFTIOP (16, r 7, r 29, .SRLI)⟩,
   ⟨48, .base 0x01d702a3, .STORE (5, r 29, r 14, 1), .STORE (5, r 29, r 14, 1)⟩,
   ⟨52, .base 0x0083de93, .SHIFTIOP (8, r 7, r 29, .SRLI), .SHIFTIOP (8, r 7, r 29, .SRLI)⟩,
   ⟨56, .base 0x01d70323, .STORE (6, r 29, r 14, 1), .STORE (6, r 29, r 14, 1)⟩,
   ⟨60, .base 0x007703a3, .STORE (7, r 7, r 14, 1), .STORE (7, r 7, r 14, 1)⟩,
   ⟨64, .base 0x018e5e93, .SHIFTIOP (24, r 28, r 29, .SRLI), .SHIFTIOP (24, r 28, r 29, .SRLI)⟩,
   ⟨68, .base 0x01d70423, .STORE (8, r 29, r 14, 1), .STORE (8, r 29, r 14, 1)⟩,
   ⟨72, .base 0x010e5e93, .SHIFTIOP (16, r 28, r 29, .SRLI), .SHIFTIOP (16, r 28, r 29, .SRLI)⟩,
   ⟨76, .base 0x01d704a3, .STORE (9, r 29, r 14, 1), .STORE (9, r 29, r 14, 1)⟩,
   ⟨80, .base 0x008e5e93, .SHIFTIOP (8, r 28, r 29, .SRLI), .SHIFTIOP (8, r 28, r 29, .SRLI)⟩,
   ⟨84, .base 0x01d70523, .STORE (10, r 29, r 14, 1), .STORE (10, r 29, r 14, 1)⟩,
   ⟨88, .base 0x01c705a3, .STORE (11, r 28, r 14, 1), .STORE (11, r 28, r 14, 1)⟩,
   ⟨92, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨94, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) :=
  [0x83,0x32,0x05,0x00,0x03,0xb3,0x05,0x00,0x83,0x33,0x06,0x00,0x03,0xbe,0x06,0x00,0x23,0x00,0x07,0x00,0xa3,0x00,0x57,0x00,0x93,0x5e,0x83,0x00,0x23,0x01,0xd7,0x01,0xa3,0x01,0x67,0x00,0x93,0xde,0x83,0x01,0x23,0x02,0xd7,0x01,0x93,0xde,0x03,0x01,0xa3,0x02,0xd7,0x01,0x93,0xde,0x83,0x00,0x23,0x03,0xd7,0x01,0xa3,0x03,0x77,0x00,0x93,0x5e,0x8e,0x01,0x23,0x04,0xd7,0x01,0x93,0x5e,0x0e,0x01,0xa3,0x04,0xd7,0x01,0x93,0x5e,0x8e,0x00,0x23,0x05,0xd7,0x01,0xa3,0x05,0xc7,0x01,0x01,0x45,0x82,0x80]

/-- Sequential Sail decode uses a machine-mode profile with C enabled and landing pads disabled. -/
structure DecodeProfile (m : Machine) : Prop where
  misa : m.regs.get? .misa = some 0x800000000014112d
  privilege : m.regs.get? .cur_privilege = some .Machine
  security : m.regs.get? .mseccfg = some 0


/-- Scalar execution selected by the two compressed instructions. -/
def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Libp2p.YamuxHeader.RISCV64
