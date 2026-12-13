import Models.WakeAtRISCV64
import Models.QuicNeedImage

noncomputable section

namespace Libp2p.QuicNeed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .base 0x00853283, .LOAD (8, r 10, r 5, false, 8), .LOAD (8, r 10, r 5, false, 8)⟩,
   ⟨4, .compressed 0x4605, .C_LI (1, r 12), .ITYPE (1, r 0, r 12, .ADDI)⟩,
   ⟨6, .base 0x00c29463, .BTYPE (8, r 12, r 5, .BNE), .BTYPE (8, r 12, r 5, .BNE)⟩,
   ⟨10, .compressed 0x6108, .C_LD (0, c 2, c 2), .LOAD (0, r 10, r 10, false, 8)⟩,
   ⟨12, .compressed 0xa81d, .C_J 27, .JAL (54, r 0)⟩,
   ⟨14, .compressed 0x461d, .C_LI (7, r 12), .ITYPE (7, r 0, r 12, .ADDI)⟩,
   ⟨16, .base 0x00c29763, .BTYPE (14, r 12, r 5, .BNE), .BTYPE (14, r 12, r 5, .BNE)⟩,
   ⟨20, .compressed 0x6d10, .C_LD (3, c 2, c 4), .LOAD (24, r 10, r 12, false, 8)⟩,
   ⟨22, .compressed 0x0612, .C_SLLI (4, r 12), .SHIFTIOP (4, r 12, r 12, .SLLI)⟩,
   ⟨24, .base 0x04060513, .ITYPE (64, r 12, r 10, .ADDI), .ITYPE (64, r 12, r 10, .ADDI)⟩,
   ⟨28, .compressed 0xa01d, .C_J 19, .JAL (38, r 0)⟩,
   ⟨30, .compressed 0x4609, .C_LI (2, r 12), .ITYPE (2, r 0, r 12, .ADDI)⟩,
   ⟨32, .base 0x00c29463, .BTYPE (8, r 12, r 5, .BNE), .BTYPE (8, r 12, r 5, .BNE)⟩,
   ⟨36, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨38, .compressed 0xa831, .C_J 14, .JAL (28, r 0)⟩,
   ⟨40, .compressed 0x460d, .C_LI (3, r 12), .ITYPE (3, r 0, r 12, .ADDI)⟩,
   ⟨42, .base 0x00c28b63, .BTYPE (22, r 12, r 5, .BEQ), .BTYPE (22, r 12, r 5, .BEQ)⟩,
   ⟨46, .compressed 0x4611, .C_LI (4, r 12), .ITYPE (4, r 0, r 12, .ADDI)⟩,
   ⟨48, .base 0x00c28863, .BTYPE (16, r 12, r 5, .BEQ), .BTYPE (16, r 12, r 5, .BEQ)⟩,
   ⟨52, .compressed 0x4615, .C_LI (5, r 12), .ITYPE (5, r 0, r 12, .ADDI)⟩,
   ⟨54, .base 0x00c28563, .BTYPE (10, r 12, r 5, .BEQ), .BTYPE (10, r 12, r 5, .BEQ)⟩,
   ⟨58, .base 0x40000513, .ITYPE (1024, r 0, r 10, .ADDI), .ITYPE (1024, r 0, r 10, .ADDI)⟩,
   ⟨62, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨64, .compressed 0x6511, .C_LUI (4, r 10), .UTYPE (4, r 10, .LUI)⟩,
   ⟨66, .compressed 0xe188, .C_SD (0, c 3, c 2), .STORE (0, r 10, r 11, 8)⟩,
   ⟨68, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨70, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

theorem linkedImage : image.map UInt8.ofBitVec = riscvImage := by decide +kernel

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_J offset => some (execute_C_J offset)
  | i => Libp2p.WakeAt.RISCV64.expand i

abbrev executeScalar := Libp2p.ShellSize.RISCV64.executeScalar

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
def executableExtent : Nat := 74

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
    | 0 => (s.regs.get? .x10).map fun p => (false, p + 8, 8)
    | 10 => (s.regs.get? .x10).map fun p => (false, p, 8)
    | 20 => (s.regs.get? .x10).map fun p => (false, p + 24, 8)
    | 66 => (s.regs.get? .x11).map fun p => (true, p, 8)
    | _ => none⟩

def siteAt (index : Fin 27) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 27) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 27) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 27) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 27) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 27) (s : Machine) (target : BitVec 64) : Machine :=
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

end Libp2p.QuicNeed.RISCV64
