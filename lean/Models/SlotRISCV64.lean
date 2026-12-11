import Models.WakeAtRISCV64

noncomputable section

namespace Libp2p.Slot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private def multiply : instruction :=
  .MUL (r 16, r 15, r 15,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

/-- Exact instruction sites reached by the linked RV64 leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x6218, .C_LD (0, c 4, c 6), .LOAD (0, r 12, r 14, false, 8)⟩,
   ⟨2, .base 0x02071793, .SHIFTIOP (32, r 14, r 15, .SLLI), .SHIFTIOP (32, r 14, r 15, .SLLI)⟩,
   ⟨6, .compressed 0x9381, .C_SRLI (32, c 7), .SHIFTIOP (32, r 15, r 15, .SRLI)⟩,
   ⟨8, .base 0x0085b803, .LOAD (8, r 11, r 16, false, 8), .LOAD (8, r 11, r 16, false, 8)⟩,
   ⟨12, .compressed 0x4881, .C_LI (0, r 17), .ITYPE (0, r 0, r 17, .ADDI)⟩,
   ⟨14, .base 0x0307f963, .BTYPE (50, r 16, r 15, .BGEU), .BTYPE (50, r 16, r 15, .BGEU)⟩,
   ⟨18, .base 0x0105b803, .LOAD (16, r 11, r 16, false, 8), .LOAD (16, r 11, r 16, false, 8)⟩,
   ⟨22, .base 0x030787b3, multiply, multiply⟩,
   ⟨26, .base 0x0005b803, .LOAD (0, r 11, r 16, false, 8), .LOAD (0, r 11, r 16, false, 8)⟩,
   ⟨30, .compressed 0x97c2, .C_ADD (r 15, r 16), .RTYPE (r 16, r 15, r 15, .ADD)⟩,
   ⟨32, .base 0x00f502b3, .RTYPE (r 15, r 10, r 5, .ADD), .RTYPE (r 15, r 10, r 5, .ADD)⟩,
   ⟨36, .base 0x0002b803, .LOAD (0, r 5, r 16, false, 8), .LOAD (0, r 5, r 16, false, 8)⟩,
   ⟨40, .base 0x02081293, .SHIFTIOP (32, r 16, r 5, .SLLI), .SHIFTIOP (32, r 16, r 5, .SLLI)⟩,
   ⟨44, .base 0x0202d293, .SHIFTIOP (32, r 5, r 5, .SRLI), .SHIFTIOP (32, r 5, r 5, .SRLI)⟩,
   ⟨48, .compressed 0x9301, .C_SRLI (32, c 6), .SHIFTIOP (32, r 14, r 14, .SRLI)⟩,
   ⟨50, .base 0x00e29763, .BTYPE (14, r 14, r 5, .BNE), .BTYPE (14, r 14, r 5, .BNE)⟩,
   ⟨54, .base 0x02085813, .SHIFTIOP (32, r 16, r 16, .SRLI), .SHIFTIOP (32, r 16, r 16, .SRLI)⟩,
   ⟨58, .base 0x00080363, .BTYPE (6, r 0, r 16, .BEQ), .BTYPE (6, r 0, r 16, .BEQ)⟩,
   ⟨62, .compressed 0x88be, .C_MV (r 17, r 15), .RTYPE (r 15, r 0, r 17, .ADD)⟩,
   ⟨64, .base 0x0116b023, .STORE (0, r 17, r 13, 8), .STORE (0, r 17, r 13, 8)⟩,
   ⟨68, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨70, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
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

/-- Includes two trailing bytes in executable memory for the conservative fetch grant. -/
def executableExtent : Nat := 74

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

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.offset with
    | 0 => (s.regs.get? .x12).map fun p => (p, 8)
    | 8 => (s.regs.get? .x11).map fun p => (p + 8#64, 8)
    | 18 => (s.regs.get? .x11).map fun p => (p + 16#64, 8)
    | 26 => (s.regs.get? .x11).map fun p => (p, 8)
    | 36 => (s.regs.get? .x5).map fun p => (p, 8)
    | 64 => (s.regs.get? .x13).map fun p => (p, 8)
    | _ => none⟩

def siteAt (index : Fin 22) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 22) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 22) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 22) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 22) (s : Machine)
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

end Libp2p.Slot.RISCV64
