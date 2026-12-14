import Models.QEventRISCV64
import Models.WakeAtRISCV64
import Models.EventRoomImage

noncomputable section

namespace Libp2p.EventRoom.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x6594, .C_LD (1, c 3, c 5), .LOAD (8, r 11, r 13, false, 8)⟩,
   ⟨2, .compressed 0x4761, .C_LI (24, r 14), .ITYPE (24, r 0, r 14, .ADDI)⟩,
   ⟨4, .base 0x02e69363, .BTYPE (38, r 14, r 13, .BNE), .BTYPE (38, r 14, r 13, .BNE)⟩,
   ⟨8, .compressed 0x6198, .C_LD (0, c 3, c 6), .LOAD (0, r 11, r 14, false, 8)⟩,
   ⟨10, .base 0x5e053783, .LOAD (1504, r 10, r 15, false, 8), .LOAD (1504, r 10, r 15, false, 8)⟩,
   ⟨14, .compressed 0x97aa, .C_ADD (r 15, r 10), .RTYPE (r 10, r 15, r 15, .ADD)⟩,
   ⟨16, .base 0x0007b803, .LOAD (0, r 15, r 16, false, 8), .LOAD (0, r 15, r 16, false, 8)⟩,
   ⟨20, .compressed 0x1821, .C_ADDI (-24, r 16), .ITYPE (-24, r 16, r 16, .ADDI)⟩,
   ⟨22, .base 0x0107b883, .LOAD (16, r 15, r 17, false, 8), .LOAD (16, r 15, r 17, false, 8)⟩,
   ⟨26, .base 0x41180833, .RTYPE (r 17, r 16, r 16, .SUB), .RTYPE (r 17, r 16, r 16, .SUB)⟩,
   ⟨30, .base 0x00e87463, .BTYPE (8, r 14, r 16, .BGEU), .BTYPE (8, r 14, r 16, .BGEU)⟩,
   ⟨34, .compressed 0x587d, .C_LI (-1, r 16), .ITYPE (-1, r 0, r 16, .ADDI)⟩,
   ⟨36, .compressed 0xa091, .C_J 34, .JAL (68, r 0)⟩,
   ⟨38, .compressed 0x4801, .C_LI (0, r 16), .ITYPE (0, r 0, r 16, .ADDI)⟩,
   ⟨40, .compressed 0xa081, .C_J 32, .JAL (64, r 0)⟩,
   ⟨42, .compressed 0x4711, .C_LI (4, r 14), .ITYPE (4, r 0, r 14, .ADDI)⟩,
   ⟨44, .base 0x00e69863, .BTYPE (16, r 14, r 13, .BNE), .BTYPE (16, r 14, r 13, .BNE)⟩,
   ⟨48, .base 0x0185b803, .LOAD (24, r 11, r 16, false, 8), .LOAD (24, r 11, r 16, false, 8)⟩,
   ⟨52, .compressed 0x0812, .C_SLLI (4, r 16), .SHIFTIOP (4, r 16, r 16, .SLLI)⟩,
   ⟨54, .base 0x04080813, .ITYPE (64, r 16, r 16, .ADDI), .ITYPE (64, r 16, r 16, .ADDI)⟩,
   ⟨58, .compressed 0xa03d, .C_J 23, .JAL (46, r 0)⟩,
   ⟨60, .compressed 0x4755, .C_LI (21, r 14), .ITYPE (21, r 0, r 14, .ADDI)⟩,
   ⟨62, .base 0x00e69863, .BTYPE (16, r 14, r 13, .BNE), .BTYPE (16, r 14, r 13, .BNE)⟩,
   ⟨66, .base 0x53853803, .LOAD (1336, r 10, r 16, false, 8), .LOAD (1336, r 10, r 16, false, 8)⟩,
   ⟨70, .compressed 0x0812, .C_SLLI (4, r 16), .SHIFTIOP (4, r 16, r 16, .SLLI)⟩,
   ⟨72, .base 0x12080813, .ITYPE (288, r 16, r 16, .ADDI), .ITYPE (288, r 16, r 16, .ADDI)⟩,
   ⟨76, .compressed 0xa831, .C_J 14, .JAL (28, r 0)⟩,
   ⟨78, .compressed 0x4719, .C_LI (6, r 14), .ITYPE (6, r 0, r 14, .ADDI)⟩,
   ⟨80, .base 0x00e68b63, .BTYPE (22, r 14, r 13, .BEQ), .BTYPE (22, r 14, r 13, .BEQ)⟩,
   ⟨84, .compressed 0x470d, .C_LI (3, r 14), .ITYPE (3, r 0, r 14, .ADDI)⟩,
   ⟨86, .base 0x00e68863, .BTYPE (16, r 14, r 13, .BEQ), .BTYPE (16, r 14, r 13, .BEQ)⟩,
   ⟨90, .compressed 0x4721, .C_LI (8, r 14), .ITYPE (8, r 0, r 14, .ADDI)⟩,
   ⟨92, .base 0x00e68563, .BTYPE (10, r 14, r 13, .BEQ), .BTYPE (10, r 14, r 13, .BEQ)⟩,
   ⟨96, .base 0x40000813, .ITYPE (1024, r 0, r 16, .ADDI), .ITYPE (1024, r 0, r 16, .ADDI)⟩,
   ⟨100, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨102, .compressed 0x6811, .C_LUI (4, r 16), .UTYPE (4, r 16, .LUI)⟩,
   ⟨104, .base 0x01063023, .STORE (0, r 16, r 12, 8), .STORE (0, r 16, r 12, 8)⟩,
   ⟨108, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨110, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

theorem linkedImage : image.map UInt8.ofBitVec = riscvImage := by decide +kernel

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_J offset => some (execute_C_J offset)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | i => Libp2p.WakeAt.RISCV64.expand i

abbrev executeScalar := Libp2p.QEvent.RISCV64.executeScalar

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

abbrev put := Discv5.RISCV64.LinuxRAM.put

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

/-- Includes the trailing bytes needed by aligned instruction fetches. -/
def executableExtent : Nat := 114

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

/-- Fetch granules and optional data address observed at one instruction. -/
structure Observation where
  pc : BitVec 64
  granules : List (BitVec 64 × Nat)
  data : Option (Bool × BitVec 64 × Nat)

def granulesAt (pc : BitVec 64) (encoding : Encoding) : List (BitVec 64 × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.offset with
    | 0 => (s.regs.get? .x11).map fun p => (false, p + 8, 8)
    | 8 => (s.regs.get? .x11).map fun p => (false, p, 8)
    | 10 => (s.regs.get? .x10).map fun p => (false, p + 1504, 8)
    | 16 => (s.regs.get? .x15).map fun p => (false, p, 8)
    | 22 => (s.regs.get? .x15).map fun p => (false, p + 16, 8)
    | 48 => (s.regs.get? .x11).map fun p => (false, p + 24, 8)
    | 66 => (s.regs.get? .x10).map fun p => (false, p + 1336, 8)
    | 104 => (s.regs.get? .x12).map fun p => (true, p, 8)
    | _ => none⟩

def siteAt (index : Fin 39) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 39) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 39) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 39) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 39) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 39) (s : Machine) (target : BitVec 64) : Machine :=
  finishAt (put (prepared base index s) .nextPC target) target

/-- A fetched trace stops on the first visit to the caller return PC. -/
inductive FirstReturn (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) (returned : state.regs.get? .PC = some stop) : FirstReturn base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : FirstReturn base stop after tail final) :
      FirstReturn base stop before (observe base site before :: tail) final

end Libp2p.EventRoom.RISCV64
