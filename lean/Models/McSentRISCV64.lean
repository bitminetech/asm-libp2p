import Models.SeenDeliveredRISCV64
import Models.CheckAddrRISCV64

noncomputable section

namespace Libp2p.McSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact RV64 instructions and their scalar Sail forms. -/
def sites : List Site :=
  [⟨0, .compressed 0x83b2, .C_MV (r 7, r 12), .RTYPE (r 12, r 0, r 7, .ADD)⟩,
   ⟨2, .base 0x0085b883, .LOAD (8, r 11, r 17, false, 8), .LOAD (8, r 11, r 17, false, 8)⟩,
   ⟨6, .compressed 0x618c, .C_LD (0, c 3, c 3), .LOAD (0, r 11, r 11, false, 8)⟩,
   ⟨8, .base 0x0055d613, .SHIFTIOP (5, r 11, r 12, .SRLI), .SHIFTIOP (5, r 11, r 12, .SRLI)⟩,
   ⟨12, .base 0x01f5f693, .ITYPE (31, r 11, r 13, .ANDI), .ITYPE (31, r 11, r 13, .ANDI)⟩,
   ⟨16, .compressed 0x0686, .C_SLLI (1, r 13), .SHIFTIOP (1, r 13, r 13, .SLLI)⟩,
   ⟨18, .base 0x05050713, .ITYPE (80, r 10, r 14, .ADDI), .ITYPE (80, r 10, r 14, .ADDI)⟩,
   ⟨22, .compressed 0x060e, .C_SLLI (3, r 12), .SHIFTIOP (3, r 12, r 12, .SLLI)⟩,
   ⟨24, .compressed 0x9732, .C_ADD (r 14, r 12), .RTYPE (r 12, r 14, r 14, .ADD)⟩,
   ⟨26, .compressed 0x631c, .C_LD (0, c 6, c 7), .LOAD (0, r 14, r 15, false, 8)⟩,
   ⟨28, .base 0x00d7d833, .RTYPE (r 13, r 15, r 16, .SRL), .RTYPE (r 13, r 15, r 16, .SRL)⟩,
   ⟨32, .base 0x00387813, .ITYPE (3, r 16, r 16, .ANDI), .ITYPE (3, r 16, r 16, .ANDI)⟩,
   ⟨36, .compressed 0x428d, .C_LI (3, r 5), .ITYPE (3, r 0, r 5, .ADDI)⟩,
   ⟨38, .base 0x0058e363, .BTYPE (6, r 5, r 17, .BLTU), .BTYPE (6, r 5, r 17, .BLTU)⟩,
   ⟨42, .compressed 0x8896, .C_MV (r 17, r 5), .RTYPE (r 5, r 0, r 17, .ADD)⟩,
   ⟨44, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨46, .base 0x01187863, .BTYPE (16, r 17, r 16, .BGEU), .BTYPE (16, r 17, r 16, .BGEU)⟩,
   ⟨50, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨52, .base 0x00d292b3, .RTYPE (r 13, r 5, r 5, .SLL), .RTYPE (r 13, r 5, r 5, .SLL)⟩,
   ⟨56, .compressed 0x9796, .C_ADD (r 15, r 5), .RTYPE (r 5, r 15, r 15, .ADD)⟩,
   ⟨58, .compressed 0xe31c, .C_SD (0, c 6, c 7), .STORE (0, r 15, r 14, 8)⟩,
   ⟨60, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨62, .base 0x00a3b023, .STORE (0, r 10, r 7, 8), .STORE (0, r 10, r 7, 8)⟩,
   ⟨66, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨68, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | other => SeenDelivered.RISCV64.expand other

def executeScalar : instruction → SailM ExecutionResult
  | .RTYPE (rs2, rs1, rd, op) => execute_RTYPE rs2 rs1 rd op
  | i => Libp2p.CheckAddr.RISCV64.executeScalar i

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

def executableExtent : Nat := 72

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

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 14 => s.regs.get? .x14
  | _ => none

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD (off, src, _, _, _) =>
        (dataRegister s src).map fun p => (false, p + off.signExtend 64, 8)
    | .STORE (off, _, src, _) =>
        (dataRegister s src).map fun p => (true, p + off.signExtend 64, 8)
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

end Libp2p.McSent.RISCV64
