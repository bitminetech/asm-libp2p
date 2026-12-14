import Models.YamuxHeaderRISCV64
import Models.VarintLengthRISCV64

noncomputable section

namespace Libp2p.ShellLayout.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private def multiply (right left dst : BitVec 5) : instruction :=
  .MUL (r right, r left, r dst,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

/-- The Linux linked image includes the final displacements of all four branches. -/
def sites : List Site :=
  [⟨0, .compressed 0x6110, .C_LD (0, c 2, c 4), .LOAD (0, r 10, r 12, false, 8)⟩,
   ⟨2, .compressed 0x6514, .C_LD (1, c 2, c 5), .LOAD (8, r 10, r 13, false, 8)⟩,
   ⟨4, .compressed 0xc621, .C_BEQZ (36, c 4), .BTYPE (72, r 0, r 12, .BEQ)⟩,
   ⟨6, .compressed 0x62c1, .C_LUI (16, r 5), .UTYPE (16, r 5, .LUI)⟩,
   ⟨8, .base 0x04c2e263, .BTYPE (68, r 12, r 5, .BLTU), .BTYPE (68, r 12, r 5, .BLTU)⟩,
   ⟨12, .compressed 0x6285, .C_LUI (1, r 5), .UTYPE (1, r 5, .LUI)⟩,
   ⟨14, .base 0x0256ef63, .BTYPE (62, r 5, r 13, .BLTU), .BTYPE (62, r 5, r 13, .BLTU)⟩,
   ⟨18, .base 0x400002b7, .UTYPE (262144, r 5, .LUI), .UTYPE (262144, r 5, .LUI)⟩,
   ⟨22, .base 0x02d2eb63, .BTYPE (54, r 13, r 5, .BLTU), .BTYPE (54, r 13, r 5, .BLTU)⟩,
   ⟨26, .compressed 0x069d, .C_ADDI (7, r 13), .ITYPE (7, r 13, r 13, .ADDI)⟩,
   ⟨28, .compressed 0x9ae1, .C_ANDI (56, c 5), .ITYPE (4088, r 13, r 13, .ANDI)⟩,
   ⟨30, .base 0x02068713, .ITYPE (32, r 13, r 14, .ADDI), .ITYPE (32, r 13, r 14, .ADDI)⟩,
   ⟨34, .base 0x10800793, .ITYPE (264, r 0, r 15, .ADDI), .ITYPE (264, r 0, r 15, .ADDI)⟩,
   ⟨38, .base 0x01860813, .ITYPE (24, r 12, r 16, .ADDI), .ITYPE (24, r 12, r 16, .ADDI)⟩,
   ⟨42, .compressed 0x42c1, .C_LI (16, r 5), .ITYPE (16, r 0, r 5, .ADDI)⟩,
   ⟨44, .base 0x02580833, multiply 5 16 16, multiply 5 16 16⟩,
   ⟨48, .compressed 0x983e, .C_ADD (r 16, r 15), .RTYPE (r 15, r 16, r 16, .ADD)⟩,
   ⟨50, .base 0x02e608b3, multiply 14 12 17, multiply 14 12 17⟩,
   ⟨54, .compressed 0x98c2, .C_ADD (r 17, r 16), .RTYPE (r 16, r 17, r 17, .ADD)⟩,
   ⟨56, .base 0x0115b023, .STORE (0, r 17, r 11, 8), .STORE (0, r 17, r 11, 8)⟩,
   ⟨60, .compressed 0xe590, .C_SD (1, c 3, c 4), .STORE (8, r 12, r 11, 8)⟩,
   ⟨62, .compressed 0xe994, .C_SD (2, c 3, c 5), .STORE (16, r 13, r 11, 8)⟩,
   ⟨64, .compressed 0xed98, .C_SD (3, c 3, c 6), .STORE (24, r 14, r 11, 8)⟩,
   ⟨66, .compressed 0xf19c, .C_SD (4, c 3, c 7), .STORE (32, r 15, r 11, 8)⟩,
   ⟨68, .base 0x0305b423, .STORE (40, r 16, r 11, 8), .STORE (40, r 16, r 11, 8)⟩,
   ⟨72, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨74, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨76, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨78, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_ANDI (imm, dst) => some (execute_C_ANDI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

def executeScalar : instruction → SailM ExecutionResult
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .RTYPE (rs2, rs1, dst, op) => execute_RTYPE rs2 rs1 dst op
  | .MUL (rs2, rs1, dst, op) => execute_MUL rs2 rs1 dst op
  | other => Libp2p.VarintLength.RISCV64.executeScalar other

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

/-- The aligned return fetch may read the two executable bytes after the image. -/
def executableExtent : Nat := 82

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
    | .LOAD (offset, _, _, _, _) => (s.regs.get? .x10).map (· + sign_extend (m := 64) offset)
    | .STORE (offset, _, _, _) => (s.regs.get? .x11).map (· + sign_extend (m := 64) offset)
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

end Libp2p.ShellLayout.RISCV64
