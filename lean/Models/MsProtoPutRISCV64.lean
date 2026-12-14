import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.MsProtoPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact Linux RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .compressed 0x6114, .C_LD (0, c 2, c 5), .LOAD (0, r 10, r 13, false, 8)⟩,
   ⟨2, .compressed 0x6518, .C_LD (1, c 2, c 6), .LOAD (8, r 10, r 14, false, 8)⟩,
   ⟨4, .compressed 0x95ba, .C_ADD (r 11, r 14), .RTYPE (r 14, r 11, r 11, .ADD)⟩,
   ⟨6, .base 0x00168713, .ITYPE (1, r 13, r 14, .ADDI), .ITYPE (1, r 13, r 14, .ADDI)⟩,
   ⟨10, .base 0x00e60423, .STORE (8, r 14, r 12, 1), .STORE (8, r 14, r 12, 1)⟩,
   ⟨14, .base 0x00960793, .ITYPE (9, r 12, r 15, .ADDI), .ITYPE (9, r 12, r 15, .ADDI)⟩,
   ⟨18, .base 0x08000813, .ITYPE (128, r 0, r 16, .ADDI), .ITYPE (128, r 0, r 16, .ADDI)⟩,
   ⟨22, .base 0x01076763, .BTYPE (14, r 16, r 14, .BLTU), .BTYPE (14, r 16, r 14, .BLTU)⟩,
   ⟨26, .compressed 0x4805, .C_LI (1, r 16), .ITYPE (1, r 0, r 16, .ADDI)⟩,
   ⟨28, .base 0x01078023, .STORE (0, r 16, r 15, 1), .STORE (0, r 16, r 15, 1)⟩,
   ⟨32, .compressed 0x0785, .C_ADDI (1, r 15), .ITYPE (1, r 15, r 15, .ADDI)⟩,
   ⟨34, .compressed 0x0705, .C_ADDI (1, r 14), .ITYPE (1, r 14, r 14, .ADDI)⟩,
   ⟨36, .compressed 0x0705, .C_ADDI (1, r 14), .ITYPE (1, r 14, r 14, .ADDI)⟩,
   ⟨38, .compressed 0xe218, .C_SD (0, c 4, c 6), .STORE (0, r 14, r 12, 8)⟩,
   ⟨40, .compressed 0x4601, .C_LI (0, r 12), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨42, .base 0x00d60c63, .BTYPE (24, r 13, r 12, .BEQ), .BTYPE (24, r 13, r 12, .BEQ)⟩,
   ⟨46, .base 0x00c588b3, .RTYPE (r 12, r 11, r 17, .ADD), .RTYPE (r 12, r 11, r 17, .ADD)⟩,
   ⟨50, .base 0x0008c883, .LOAD (0, r 17, r 17, true, 1), .LOAD (0, r 17, r 17, true, 1)⟩,
   ⟨54, .base 0x00c78833, .RTYPE (r 12, r 15, r 16, .ADD), .RTYPE (r 12, r 15, r 16, .ADD)⟩,
   ⟨58, .base 0x01180023, .STORE (0, r 17, r 16, 1), .STORE (0, r 17, r 16, 1)⟩,
   ⟨62, .compressed 0x0605, .C_ADDI (1, r 12), .ITYPE (1, r 12, r 12, .ADDI)⟩,
   ⟨64, .compressed 0xb7ed, .C_J (-11), .JAL (-22, r 0)⟩,
   ⟨66, .base 0x00c78833, .RTYPE (r 12, r 15, r 16, .ADD), .RTYPE (r 12, r 15, r 16, .ADD)⟩,
   ⟨70, .compressed 0x48a9, .C_LI (10, r 17), .ITYPE (10, r 0, r 17, .ADDI)⟩,
   ⟨72, .base 0x01180023, .STORE (0, r 17, r 16, 1), .STORE (0, r 17, r 16, 1)⟩,
   ⟨76, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨78, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | .C_SUB (dst, src) => some (execute_C_SUB dst src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_ADDI (offset, dest) => some (execute_C_ADDI offset dest)
  | .C_J offset => some (execute_C_J offset)
  | other => GsReady.RISCV64.expand other

def executeScalar : instruction → SailM ExecutionResult
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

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

def executableExtent : Nat := 82

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

/-- Fetch granules and optional data address observed at one instruction. -/
structure Observation where
  pc : BitVec 64
  granules : List (BitVec 64 × Nat)
  data : Option (BitVec 64 × Nat)

def granulesAt (pc : BitVec 64) (encoding : Encoding) : List (BitVec 64 × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 17 => s.regs.get? .x17
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 15 => s.regs.get? .x15
  | _ => none

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD (offset, src, _, _, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | .STORE (offset, _, src, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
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

end Libp2p.MsProtoPut.RISCV64
