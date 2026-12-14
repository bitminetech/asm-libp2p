import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.IpCount.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact Linux RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .base 0x53053683, .LOAD (1328, r 10, r 13, false, 8), .LOAD (1328, r 10, r 13, false, 8)⟩,
   ⟨4, .base 0x53853703, .LOAD (1336, r 10, r 14, false, 8), .LOAD (1336, r 10, r 14, false, 8)⟩,
   ⟨8, .compressed 0x619c, .C_LD (0, c 3, c 7), .LOAD (0, r 11, r 15, false, 8)⟩,
   ⟨10, .base 0x0085b383, .LOAD (8, r 11, r 7, false, 8), .LOAD (8, r 11, r 7, false, 8)⟩,
   ⟨14, .base 0x0105be03, .LOAD (16, r 11, r 28, false, 8), .LOAD (16, r 11, r 28, false, 8)⟩,
   ⟨18, .compressed 0x4801, .C_LI (0, r 16), .ITYPE (0, r 0, r 16, .ADDI)⟩,
   ⟨20, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨22, .compressed 0xcb05, .C_BEQZ (24, c 6), .BTYPE (48, r 0, r 14, .BEQ)⟩,
   ⟨24, .base 0x00d502b3, .RTYPE (r 13, r 10, r 5, .ADD), .RTYPE (r 13, r 10, r 5, .ADD)⟩,
   ⟨28, .base 0x0042e303, .LOAD (4, r 5, r 6, true, 4), .LOAD (4, r 5, r 6, true, 4)⟩,
   ⟨32, .base 0x01131f63, .BTYPE (30, r 17, r 6, .BNE), .BTYPE (30, r 17, r 6, .BNE)⟩,
   ⟨36, .base 0x0602b303, .LOAD (96, r 5, r 6, false, 8), .LOAD (96, r 5, r 6, false, 8)⟩,
   ⟨40, .base 0x00f31b63, .BTYPE (22, r 15, r 6, .BNE), .BTYPE (22, r 15, r 6, .BNE)⟩,
   ⟨44, .base 0x0682b303, .LOAD (104, r 5, r 6, false, 8), .LOAD (104, r 5, r 6, false, 8)⟩,
   ⟨48, .base 0x00731763, .BTYPE (14, r 7, r 6, .BNE), .BTYPE (14, r 7, r 6, .BNE)⟩,
   ⟨52, .base 0x0702b303, .LOAD (112, r 5, r 6, false, 8), .LOAD (112, r 5, r 6, false, 8)⟩,
   ⟨56, .base 0x01c31363, .BTYPE (6, r 28, r 6, .BNE), .BTYPE (6, r 28, r 6, .BNE)⟩,
   ⟨60, .compressed 0x0805, .C_ADDI (1, r 16), .ITYPE (1, r 16, r 16, .ADDI)⟩,
   ⟨62, .base 0x0b868693, .ITYPE (184, r 13, r 13, .ADDI), .ITYPE (184, r 13, r 13, .ADDI)⟩,
   ⟨66, .compressed 0x177d, .C_ADDI (-1, r 14), .ITYPE (-1, r 14, r 14, .ADDI)⟩,
   ⟨68, .compressed 0xbfc9, .C_J (-23), .JAL (-46, r 0)⟩,
   ⟨70, .base 0x01063023, .STORE (0, r 16, r 12, 8), .STORE (0, r 16, r 12, 8)⟩,
   ⟨74, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨76, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

def executableExtent : Nat := 80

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

def siteAt (index : Fin 24) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 24) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 24) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 24) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 24) (s : Machine)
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

end Libp2p.IpCount.RISCV64
