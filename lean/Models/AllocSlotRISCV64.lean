import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.AllocSlot.RISCV64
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
   ⟨4, .compressed 0x691c, .C_LD (2, c 2, c 7), .LOAD (16, r 10, r 15, false, 8)⟩,
   ⟨6, .compressed 0xcb0d, .C_BEQZ (25, c 6), .BTYPE (50, r 0, r 14, .BEQ)⟩,
   ⟨8, .base 0x00d58833, .RTYPE (r 13, r 11, r 16, .ADD), .RTYPE (r 13, r 11, r 16, .ADD)⟩,
   ⟨12, .base 0x00083883, .LOAD (0, r 16, r 17, false, 8), .LOAD (0, r 16, r 17, false, 8)⟩,
   ⟨16, .base 0x0208d293, .SHIFTIOP (32, r 17, r 5, .SRLI), .SHIFTIOP (32, r 17, r 5, .SRLI)⟩,
   ⟨20, .base 0x00028563, .BTYPE (10, r 0, r 5, .BEQ), .BTYPE (10, r 0, r 5, .BEQ)⟩,
   ⟨24, .compressed 0x96be, .C_ADD (r 13, r 15), .RTYPE (r 15, r 13, r 13, .ADD)⟩,
   ⟨26, .compressed 0x177d, .C_ADDI (-1, r 14), .ITYPE (-1, r 14, r 14, .ADDI)⟩,
   ⟨28, .compressed 0xb7ed, .C_J (-11), .JAL (-22, r 0)⟩,
   ⟨30, .compressed 0x0885, .C_ADDI (1, r 17), .ITYPE (1, r 17, r 17, .ADDI)⟩,
   ⟨32, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨34, .compressed 0x1282, .C_SLLI (32, r 5), .SHIFTIOP (32, r 5, r 5, .SLLI)⟩,
   ⟨36, .base 0x0058e8b3, .RTYPE (r 5, r 17, r 17, .OR), .RTYPE (r 5, r 17, r 17, .OR)⟩,
   ⟨40, .base 0x01183023, .STORE (0, r 17, r 16, 8), .STORE (0, r 17, r 16, 8)⟩,
   ⟨44, .compressed 0x0821, .C_ADDI (8, r 16), .ITYPE (8, r 16, r 16, .ADDI)⟩,
   ⟨46, .compressed 0x17e1, .C_ADDI (-8, r 15), .ITYPE (-8, r 15, r 15, .ADDI)⟩,
   ⟨48, .compressed 0xc789, .C_BEQZ (5, c 7), .BTYPE (10, r 0, r 15, .BEQ)⟩,
   ⟨50, .base 0x00083023, .STORE (0, r 0, r 16, 8), .STORE (0, r 0, r 16, 8)⟩,
   ⟨54, .compressed 0xbfdd, .C_J (-5), .JAL (-10, r 0)⟩,
   ⟨56, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨58, .compressed 0xe214, .C_SD (0, c 4, c 5), .STORE (0, r 13, r 12, 8)⟩,
   ⟨60, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨62, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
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

def executableExtent : Nat := 66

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
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 17 => s.regs.get? .x17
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

def siteAt (index : Fin 25) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 25) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 25) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 25) (s : Machine)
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

end Libp2p.AllocSlot.RISCV64
