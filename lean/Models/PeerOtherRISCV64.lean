import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact Linux RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .base 0x51053683, .LOAD (1296, r 10, r 13, false, 8), .LOAD (1296, r 10, r 13, false, 8)⟩,
   ⟨4, .base 0x51853703, .LOAD (1304, r 10, r 14, false, 8), .LOAD (1304, r 10, r 14, false, 8)⟩,
   ⟨8, .compressed 0x619c, .C_LD (0, c 3, c 7), .LOAD (0, r 11, r 15, false, 8)⟩,
   ⟨10, .base 0x0085b803, .LOAD (8, r 11, r 16, false, 8), .LOAD (8, r 11, r 16, false, 8)⟩,
   ⟨14, .compressed 0x4899, .C_LI (6, r 17), .ITYPE (6, r 0, r 17, .ADDI)⟩,
   ⟨16, .compressed 0xc315, .C_BEQZ (18, c 6), .BTYPE (36, r 0, r 14, .BEQ)⟩,
   ⟨18, .base 0x01068d63, .BTYPE (26, r 16, r 13, .BEQ), .BTYPE (26, r 16, r 13, .BEQ)⟩,
   ⟨22, .base 0x00d502b3, .RTYPE (r 13, r 10, r 5, .ADD), .RTYPE (r 13, r 10, r 5, .ADD)⟩,
   ⟨26, .base 0x0042e303, .LOAD (4, r 5, r 6, true, 4), .LOAD (4, r 5, r 6, true, 4)⟩,
   ⟨30, .base 0x01131763, .BTYPE (14, r 17, r 6, .BNE), .BTYPE (14, r 17, r 6, .BNE)⟩,
   ⟨34, .base 0x0102b303, .LOAD (16, r 5, r 6, false, 8), .LOAD (16, r 5, r 6, false, 8)⟩,
   ⟨38, .base 0x00f31363, .BTYPE (6, r 15, r 6, .BNE), .BTYPE (6, r 15, r 6, .BNE)⟩,
   ⟨42, .compressed 0xa031, .C_J 6, .JAL (12, r 0)⟩,
   ⟨44, .base 0x69068693, .ITYPE (1680, r 13, r 13, .ADDI), .ITYPE (1680, r 13, r 13, .ADDI)⟩,
   ⟨48, .compressed 0x177d, .C_ADDI (-1, r 14), .ITYPE (-1, r 14, r 14, .ADDI)⟩,
   ⟨50, .compressed 0xbff9, .C_J (-17), .JAL (-34, r 0)⟩,
   ⟨52, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨54, .compressed 0xe214, .C_SD (0, c 4, c 5), .STORE (0, r 13, r 12, 8)⟩,
   ⟨56, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨58, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_ADDI (offset, dest) => some (execute_C_ADDI offset dest)
  | .C_J offset => some (execute_C_J offset)
  | other => GsReady.RISCV64.expand other

abbrev executeScalar := Libp2p.ShellAddress.RISCV64.executeScalar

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

def executableExtent : Nat := 62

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
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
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

def siteAt (index : Fin 20) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 20) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 20) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 20) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 20) (s : Machine)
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

end Libp2p.PeerOther.RISCV64
