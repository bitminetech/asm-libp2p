import Models.SeenDeliveredRISCV64
import Models.CheckAddrRISCV64

noncomputable section

namespace Libp2p.PartialFlags.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
def multiply (right left dest : regidx) : instruction :=
  .MUL (right, left, dest,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

/-- Exact Linux RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .base 0x4c053283, .LOAD (1216, r 10, r 5, false, 8), .LOAD (1216, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x04028563, .BTYPE (74, r 0, r 5, .BEQ), .BTYPE (74, r 0, r 5, .BEQ)⟩,
   ⟨8, .base 0x0005b303, .LOAD (0, r 11, r 6, false, 8), .LOAD (0, r 11, r 6, false, 8)⟩,
   ⟨12, .base 0x53053283, .LOAD (1328, r 10, r 5, false, 8), .LOAD (1328, r 10, r 5, false, 8)⟩,
   ⟨16, .compressed 0x92aa, .C_ADD (r 5, r 10), .RTYPE (r 10, r 5, r 5, .ADD)⟩,
   ⟨18, .base 0x0b800393, .ITYPE (184, r 0, r 7, .ADDI), .ITYPE (184, r 0, r 7, .ADDI)⟩,
   ⟨22, .base 0x027303b3, multiply (r 7) (r 6) (r 7), multiply (r 7) (r 6) (r 7)⟩,
   ⟨26, .compressed 0x929e, .C_ADD (r 5, r 7), .RTYPE (r 7, r 5, r 5, .ADD)⟩,
   ⟨28, .base 0x0482b283, .LOAD (72, r 5, r 5, false, 8), .LOAD (72, r 5, r 5, false, 8)⟩,
   ⟨32, .base 0x0402f293, .ITYPE (64, r 5, r 5, .ANDI), .ITYPE (64, r 5, r 5, .ANDI)⟩,
   ⟨36, .base 0x02028563, .BTYPE (42, r 0, r 5, .BEQ), .BTYPE (42, r 0, r 5, .BEQ)⟩,
   ⟨40, .base 0x54853283, .LOAD (1352, r 10, r 5, false, 8), .LOAD (1352, r 10, r 5, false, 8)⟩,
   ⟨44, .base 0x02530333, multiply (r 5) (r 6) (r 6), multiply (r 5) (r 6) (r 6)⟩,
   ⟨48, .base 0x0085b283, .LOAD (8, r 11, r 5, false, 8), .LOAD (8, r 11, r 5, false, 8)⟩,
   ⟨52, .compressed 0x9316, .C_ADD (r 6, r 5), .RTYPE (r 5, r 6, r 6, .ADD)⟩,
   ⟨54, .compressed 0x031a, .C_SLLI (6, r 6), .SHIFTIOP (6, r 6, r 6, .SLLI)⟩,
   ⟨56, .base 0x55053283, .LOAD (1360, r 10, r 5, false, 8), .LOAD (1360, r 10, r 5, false, 8)⟩,
   ⟨60, .compressed 0x92aa, .C_ADD (r 5, r 10), .RTYPE (r 10, r 5, r 5, .ADD)⟩,
   ⟨62, .compressed 0x9316, .C_ADD (r 6, r 5), .RTYPE (r 5, r 6, r 6, .ADD)⟩,
   ⟨64, .base 0x00033303, .LOAD (0, r 6, r 6, false, 8), .LOAD (0, r 6, r 6, false, 8)⟩,
   ⟨68, .base 0x00335313, .SHIFTIOP (3, r 6, r 6, .SRLI), .SHIFTIOP (3, r 6, r 6, .SRLI)⟩,
   ⟨72, .base 0x00337313, .ITYPE (3, r 6, r 6, .ANDI), .ITYPE (3, r 6, r 6, .ANDI)⟩,
   ⟨76, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨78, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨80, .base 0x00663023, .STORE (0, r 6, r 12, 8), .STORE (0, r 6, r 12, 8)⟩,
   ⟨84, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨86, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | other => SeenDelivered.RISCV64.expand other

abbrev executeScalar := Libp2p.CheckAddr.RISCV64.executeScalar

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
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | _ => none

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD (off, src, _, _, _) | .STORE (off, _, src, _) =>
        (dataRegister s src).map fun p => (p + off.signExtend 64, 8)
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

end Libp2p.PartialFlags.RISCV64
