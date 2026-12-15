import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.StreamFindProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Linked RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .base 0x5a853683, .LOAD (1448, r 10, r 13, false, 8), .LOAD (1448, r 10, r 13, false, 8)⟩,
   ⟨4, .compressed 0x96aa, .C_ADD (r 13, r 10), .RTYPE (r 10, r 13, r 13, .ADD)⟩,
   ⟨6, .base 0x5b053703, .LOAD (1456, r 10, r 14, false, 8), .LOAD (1456, r 10, r 14, false, 8)⟩,
   ⟨10, .compressed 0x619c, .C_LD (0, c 3, c 7), .LOAD (0, r 11, r 15, false, 8)⟩,
   ⟨12, .base 0x0085b803, .LOAD (8, r 11, r 16, false, 8), .LOAD (8, r 11, r 16, false, 8)⟩,
   ⟨16, .base 0x410787b3, .RTYPE (r 16, r 15, r 15, .SUB), .RTYPE (r 16, r 15, r 15, .SUB)⟩,
   ⟨20, .compressed 0x17fd, .C_ADDI (-1, r 15), .ITYPE (-1, r 15, r 15, .ADDI)⟩,
   ⟨22, .compressed 0x982e, .C_ADD (r 16, r 11), .RTYPE (r 11, r 16, r 16, .ADD)⟩,
   ⟨24, .compressed 0x0841, .C_ADDI (16, r 16), .ITYPE (16, r 16, r 16, .ADDI)⟩,
   ⟨26, .compressed 0x4881, .C_LI (0, r 17), .ITYPE (0, r 0, r 17, .ADDI)⟩,
   ⟨28, .base 0x02e88963, .BTYPE (50, r 14, r 17, .BEQ), .BTYPE (50, r 14, r 17, .BEQ)⟩,
   ⟨32, .base 0x0006b283, .LOAD (0, r 13, r 5, false, 8), .LOAD (0, r 13, r 5, false, 8)⟩,
   ⟨36, .base 0x02f29163, .BTYPE (34, r 15, r 5, .BNE), .BTYPE (34, r 15, r 5, .BNE)⟩,
   ⟨40, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨42, .base 0x02f30363, .BTYPE (38, r 15, r 6, .BEQ), .BTYPE (38, r 15, r 6, .BEQ)⟩,
   ⟨46, .base 0x006803b3, .RTYPE (r 6, r 16, r 7, .ADD), .RTYPE (r 6, r 16, r 7, .ADD)⟩,
   ⟨50, .base 0x00668e33, .RTYPE (r 6, r 13, r 28, .ADD), .RTYPE (r 6, r 13, r 28, .ADD)⟩,
   ⟨54, .base 0x0003c383, .LOAD (0, r 7, r 7, true, 1), .LOAD (0, r 7, r 7, true, 1)⟩,
   ⟨58, .base 0x008e4e03, .LOAD (8, r 28, r 28, true, 1), .LOAD (8, r 28, r 28, true, 1)⟩,
   ⟨62, .base 0x01c39463, .BTYPE (8, r 28, r 7, .BNE), .BTYPE (8, r 28, r 7, .BNE)⟩,
   ⟨66, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨68, .compressed 0xb7dd, .C_J (-13), .JAL (-26, r 0)⟩,
   ⟨70, .base 0x08868693, .ITYPE (136, r 13, r 13, .ADDI), .ITYPE (136, r 13, r 13, .ADDI)⟩,
   ⟨74, .compressed 0x0885, .C_ADDI (1, r 17), .ITYPE (1, r 17, r 17, .ADDI)⟩,
   ⟨76, .compressed 0xbfc1, .C_J (-24), .JAL (-48, r 0)⟩,
   ⟨78, .compressed 0x58fd, .C_LI (-1, r 17), .ITYPE (-1, r 0, r 17, .ADDI)⟩,
   ⟨80, .base 0x01163023, .STORE (0, r 17, r 12, 8), .STORE (0, r 17, r 12, 8)⟩,
   ⟨84, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨86, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

def executableExtent : Nat := 90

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
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 28 => s.regs.get? .x28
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

def siteAt (index : Fin 29) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 29) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 29) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 29) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 29) (s : Machine)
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

end Libp2p.StreamFindProto.RISCV64
