import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import Models.RISCV64LinuxRAM

noncomputable section

namespace Libp2p.VarintLength.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource

/-- A single architectural register update in the pinned sequential model. -/
abbrev put := Discv5.RISCV64.LinuxRAM.put

/-- The ordinary Linux RAM edge stores the eight little-endian bytes. -/
def patchByte (s : Machine) (physical : BitVec 64) (byte : BitVec 8) : Machine :=
  { s with mem := s.mem.insert physical.toNat byte }

def patchWord (s : Machine) (physical value : BitVec 64) : Machine :=
  (List.range 8).foldl
    (fun m i => patchByte m (physical + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) s

/-- Stable ordinary RAM, translation and permission grants for one output word. -/
structure OrdinaryWordWrite (s : Machine) (address physical : BitVec 64) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 8 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ word : BitVec 64,
    (mem_write_value (.Physaddr physical) 8 word (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchWord s physical word)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : BitVec 64, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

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

/-- The final linked image has already resolved the two compressed branch relocations. -/
def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .compressed 0x4305, .C_LI (1, r 6), .ITYPE (1, r 0, r 6, .ADDI)⟩,
   ⟨6, .base 0x08000393, .ITYPE (128, r 0, r 7, .ADDI), .ITYPE (128, r 0, r 7, .ADDI)⟩,
   ⟨10, .base 0x0072e663, .BTYPE (12, r 7, r 5, .BLTU), .BTYPE (12, r 7, r 5, .BLTU)⟩,
   ⟨14, .base 0x0072d293, .SHIFTIOP (7, r 5, r 5, .SRLI), .SHIFTIOP (7, r 5, r 5, .SRLI)⟩,
   ⟨18, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨20, .compressed 0xbfdd, .C_J (2043), .JAL (2097142, r 0)⟩,
   ⟨22, .base 0x0065b023, .STORE (0, r 6, r 11, 8), .STORE (0, r 6, r 11, 8)⟩,
   ⟨26, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨28, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

/-- Linked image, with branch relocations resolved. -/
def image : List (BitVec 8) :=
  [0x83,0x32,0x05,0x00,0x05,0x43,0x93,0x03,0x00,0x08,
   0x63,0xe6,0x72,0x00,0x93,0xd2,0x72,0x00,0x05,0x03,
   0xdd,0xbf,0x23,0xb0,0x65,0x00,0x01,0x45,0x82,0x80]

/-- Decoder features supplied by the OS/CPU execution profile. This is independent of
privilege mode, so a Linux user-mode caller can establish it from its CPU configuration. -/
structure DecodeProfile (m : Machine) : Prop where
  compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m
  noLandingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m

/-- The compressed forms in this leaf expand without reading or writing machine state. -/
def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

/-- Only the pinned Sail handlers used by the leaf are selected. -/
def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .LOAD (imm, rs, dst, unsigned, width) => execute_LOAD imm rs dst unsigned width
  | .STORE (imm, src, rs, width) => execute_STORE imm src rs width
  | .SHIFTIOP (amount, rs, dst, op) => execute_SHIFTIOP amount rs dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, rs, dst) => execute_JALR imm rs dst
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

/-- Retire a decoded instruction, using its original encoded width. -/
def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

/-- The aligned return fetch may read the two executable bytes after the image. -/
def executableExtent : Nat := 32

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

/-- Fetch granules and optional data address observed at one instruction. -/
structure Observation where
  pc : BitVec 64
  granules : List (BitVec 64 × Nat)
  data : Option (BitVec 64)

def granulesAt (pc : BitVec 64) (encoding : Encoding) : List (BitVec 64 × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match encoding with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD _ => s.regs.get? .x10
    | .STORE _ => s.regs.get? .x11
    | _ => none⟩

def siteAt (index : Fin 10) : Site := sites[index.val]'(by exact index.isLt)

def sitePC (base : BitVec 64) (index : Fin 10) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 10) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 10) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def writeAdvanced (base : BitVec 64) (index : Fin 10) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

/-- Each replay step records actual Sail fetch, decode and retirement. -/
inductive Replay (base : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Replay base s [] s
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Replay base after tail final) :
      Replay base before (observe base site before :: tail) final

/-- A fetched trace stops on the first visit to the caller return PC. -/
inductive FirstReturn (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) (returned : state.regs.get? .PC = some stop) : FirstReturn base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : FirstReturn base stop after tail final) :
      FirstReturn base stop before (observe base site before :: tail) final

end Libp2p.VarintLength.RISCV64
