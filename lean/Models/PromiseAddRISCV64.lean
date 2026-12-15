import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.PromiseAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact Linux RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .base 0x40000693, .ITYPE (1024, r 0, r 13, .ADDI), .ITYPE (1024, r 0, r 13, .ADDI)⟩,
   ⟨4, .compressed 0x577d, .C_LI (-1, r 14), .ITYPE (-1, r 0, r 14, .ADDI)⟩,
   ⟨6, .compressed 0xca8d, .C_BEQZ (25, c 5), .BTYPE (50, r 0, r 13, .BEQ)⟩,
   ⟨8, .compressed 0x619c, .C_LD (0, c 3, c 7), .LOAD (0, r 11, r 15, false, 8)⟩,
   ⟨10, .base 0x00e78663, .BTYPE (12, r 14, r 15, .BEQ), .BTYPE (12, r 14, r 15, .BEQ)⟩,
   ⟨14, .base 0x03858593, .ITYPE (56, r 11, r 11, .ADDI), .ITYPE (56, r 11, r 11, .ADDI)⟩,
   ⟨18, .compressed 0x16fd, .C_ADDI (-1, r 13), .ITYPE (-1, r 13, r 13, .ADDI)⟩,
   ⟨20, .compressed 0xbfcd, .C_J (-7), .JAL (-14, r 0)⟩,
   ⟨22, .compressed 0x611c, .C_LD (0, c 2, c 7), .LOAD (0, r 10, r 15, false, 8)⟩,
   ⟨24, .compressed 0xe19c, .C_SD (0, c 3, c 7), .STORE (0, r 15, r 11, 8)⟩,
   ⟨26, .compressed 0x651c, .C_LD (1, c 2, c 7), .LOAD (8, r 10, r 15, false, 8)⟩,
   ⟨28, .base 0x03853803, .LOAD (56, r 10, r 16, false, 8), .LOAD (56, r 10, r 16, false, 8)⟩,
   ⟨32, .compressed 0x97c2, .C_ADD (r 15, r 16), .RTYPE (r 16, r 15, r 15, .ADD)⟩,
   ⟨34, .compressed 0xe59c, .C_SD (1, c 3, c 7), .STORE (8, r 15, r 11, 8)⟩,
   ⟨36, .compressed 0x691c, .C_LD (2, c 2, c 7), .LOAD (16, r 10, r 15, false, 8)⟩,
   ⟨38, .compressed 0xe99c, .C_SD (2, c 3, c 7), .STORE (16, r 15, r 11, 8)⟩,
   ⟨40, .compressed 0x6d1c, .C_LD (3, c 2, c 7), .LOAD (24, r 10, r 15, false, 8)⟩,
   ⟨42, .compressed 0xed9c, .C_SD (3, c 3, c 7), .STORE (24, r 15, r 11, 8)⟩,
   ⟨44, .compressed 0x711c, .C_LD (4, c 2, c 7), .LOAD (32, r 10, r 15, false, 8)⟩,
   ⟨46, .compressed 0xf19c, .C_SD (4, c 3, c 7), .STORE (32, r 15, r 11, 8)⟩,
   ⟨48, .compressed 0x751c, .C_LD (5, c 2, c 7), .LOAD (40, r 10, r 15, false, 8)⟩,
   ⟨50, .compressed 0xf59c, .C_SD (5, c 3, c 7), .STORE (40, r 15, r 11, 8)⟩,
   ⟨52, .compressed 0x791c, .C_LD (6, c 2, c 7), .LOAD (48, r 10, r 15, false, 8)⟩,
   ⟨54, .compressed 0xf99c, .C_SD (6, c 3, c 7), .STORE (48, r 15, r 11, 8)⟩,
   ⟨56, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨58, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

def siteAt (index : Fin 26) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 26) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 26) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 26) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 26) (s : Machine)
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

end Libp2p.PromiseAdd.RISCV64
