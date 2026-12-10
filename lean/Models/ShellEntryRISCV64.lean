import Models.ShellSizeRISCV64

noncomputable section

namespace Libp2p.ShellEntry.RISCV64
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

/-- Exact instructions and compressed expansions in the Linux linked leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x618c, .C_LD (0, c 3, c 3), .LOAD (0, r 11, r 11, false, 8)⟩,
   ⟨2, .compressed 0x1582, .C_SLLI (32, r 11), .SHIFTIOP (32, r 11, r 11, .SLLI)⟩,
   ⟨4, .compressed 0x9181, .C_SRLI (32, c 3), .SHIFTIOP (32, r 11, r 11, .SRLI)⟩,
   ⟨6, .compressed 0x4701, .C_LI (0, r 14), .ITYPE (0, r 0, r 14, .ADDI)⟩,
   ⟨8, .compressed 0x6514, .C_LD (1, c 2, c 5), .LOAD (8, r 10, r 13, false, 8)⟩,
   ⟨10, .base 0x00d5f763, .BTYPE (14, r 13, r 11, .BGEU), .BTYPE (14, r 13, r 11, .BGEU)⟩,
   ⟨14, .compressed 0x6d34, .C_LD (11, c 2, c 5), .LOAD (88, r 10, r 13, false, 8)⟩,
   ⟨16, .compressed 0x6d1c, .C_LD (3, c 2, c 7), .LOAD (24, r 10, r 15, false, 8)⟩,
   ⟨18, .base 0x02f58733, multiply 15 11 14, multiply 15 11 14⟩,
   ⟨22, .compressed 0x9736, .C_ADD (r 14, r 13), .RTYPE (r 13, r 14, r 14, .ADD)⟩,
   ⟨24, .compressed 0xe218, .C_SD (0, c 4, c 6), .STORE (0, r 14, r 12, 8)⟩,
   ⟨26, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨28, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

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
    | .LOAD (offset, .Regidx source, _, _, _) =>
      if source = 11#5 then s.regs.get? .x11
      else (s.regs.get? .x10).map (· + sign_extend (m := 64) offset)
    | .STORE _ => s.regs.get? .x12
    | _ => none⟩

def siteAt (index : Fin 13) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 13) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 13) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 13) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 13) (s : Machine)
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

end Libp2p.ShellEntry.RISCV64
