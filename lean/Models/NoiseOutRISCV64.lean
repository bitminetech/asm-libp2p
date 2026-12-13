import Models.WakeAtRISCV64
import Models.NoiseOutImage

noncomputable section

namespace Libp2p.NoiseOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x6d54, .C_LD (19, c 2, c 5), .LOAD (152, r 10, r 13, false, 8)⟩,
   ⟨2, .compressed 0x6198, .C_LD (0, c 3, c 6), .LOAD (0, r 11, r 14, false, 8)⟩,
   ⟨4, .base 0x30000793, .ITYPE (768, r 0, r 15, .ADDI), .ITYPE (768, r 0, r 15, .ADDI)⟩,
   ⟨8, .compressed 0x8f95, .C_SUB (c 7, c 5), .RTYPE (r 13, r 15, r 15, .SUB)⟩,
   ⟨10, .base 0x00e7ed63, .BTYPE (26, r 14, r 15, .BLTU), .BTYPE (26, r 14, r 15, .BLTU)⟩,
   ⟨14, .compressed 0x9736, .C_ADD (r 14, r 13), .RTYPE (r 13, r 14, r 14, .ADD)⟩,
   ⟨16, .compressed 0xed58, .C_SD (19, c 2, c 6), .STORE (152, r 14, r 10, 8)⟩,
   ⟨18, .compressed 0x651c, .C_LD (1, c 2, c 7), .LOAD (8, r 10, r 15, false, 8)⟩,
   ⟨20, .base 0x0407f793, .ITYPE (64, r 15, r 15, .ANDI), .ITYPE (64, r 15, r 15, .ANDI)⟩,
   ⟨24, .compressed 0xe399, .C_BNEZ (3, c 7), .BTYPE (6, r 0, r 15, .BNE)⟩,
   ⟨26, .base 0x64e53c23, .STORE (1624, r 14, r 10, 8), .STORE (1624, r 14, r 10, 8)⟩,
   ⟨30, .compressed 0xe214, .C_SD (0, c 4, c 5), .STORE (0, r 13, r 12, 8)⟩,
   ⟨32, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨34, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨36, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨38, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

theorem linkedImage : image.map UInt8.ofBitVec = riscvImage := by decide +kernel

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_SD (imm, dst, src) => some (execute_C_SD imm dst src)
  | .C_SUB (dst, src) => some (execute_C_SUB dst src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | i => Libp2p.ShellSize.RISCV64.expand i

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
def executableExtent : Nat := 42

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
    | 0 => (s.regs.get? .x10).map fun p => (false, p + 152, 8)
    | 2 => (s.regs.get? .x11).map fun p => (false, p, 8)
    | 16 => (s.regs.get? .x10).map fun p => (true, p + 152, 8)
    | 18 => (s.regs.get? .x10).map fun p => (false, p + 8, 8)
    | 26 => (s.regs.get? .x10).map fun p => (true, p + 1624, 8)
    | 30 => (s.regs.get? .x12).map fun p => (true, p, 8)
    | _ => none⟩

def siteAt (index : Fin 16) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 16) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 16) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 16) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 16) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 16) (s : Machine) (target : BitVec 64) : Machine :=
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

end Libp2p.NoiseOut.RISCV64
