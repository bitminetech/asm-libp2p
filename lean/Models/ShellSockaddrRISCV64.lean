import Models.ShellSizeRISCV64
import Reference.ShellSockaddr

noncomputable section

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

/-- Scalar and compressed instructions reached by the Linux RV64 leaf. -/
def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x00853303, .LOAD (8, r 10, r 6, false, 8), .LOAD (8, r 10, r 6, false, 8)⟩,
   ⟨8, .base 0x0ff37393, .ITYPE (255, r 6, r 7, .ANDI), .ITYPE (255, r 6, r 7, .ANDI)⟩,
   ⟨12, .compressed 0x03a2, .C_SLLI (8, r 7), .SHIFTIOP (8, r 7, r 7, .SLLI)⟩,
   ⟨14, .base 0x00835313, .SHIFTIOP (8, r 6, r 6, .SRLI), .SHIFTIOP (8, r 6, r 6, .SRLI)⟩,
   ⟨18, .base 0x0ff37313, .ITYPE (255, r 6, r 6, .ANDI), .ITYPE (255, r 6, r 6, .ANDI)⟩,
   ⟨22, .base 0x00736333, .RTYPE (r 7, r 6, r 6, .OR), .RTYPE (r 7, r 6, r 6, .OR)⟩,
   ⟨26, .base 0x0005b023, .STORE (0, r 0, r 11, 8), .STORE (0, r 0, r 11, 8)⟩,
   ⟨30, .base 0x0005b423, .STORE (8, r 0, r 11, 8), .STORE (8, r 0, r 11, 8)⟩,
   ⟨34, .base 0x0005b823, .STORE (16, r 0, r 11, 8), .STORE (16, r 0, r 11, 8)⟩,
   ⟨38, .base 0x0005bc23, .STORE (24, r 0, r 11, 8), .STORE (24, r 0, r 11, 8)⟩,
   ⟨42, .compressed 0x4e19, .C_LI (6, r 28), .ITYPE (6, r 0, r 28, .ADDI)⟩,
   ⟨44, .base 0x03c28063, .BTYPE (32, r 28, r 5, .BEQ), .BTYPE (32, r 28, r 5, .BEQ)⟩,
   ⟨48, .compressed 0x4389, .C_LI (2, r 7), .ITYPE (2, r 0, r 7, .ADDI)⟩,
   ⟨50, .base 0x00759023, .STORE (0, r 7, r 11, 2), .STORE (0, r 7, r 11, 2)⟩,
   ⟨54, .base 0x00659123, .STORE (2, r 6, r 11, 2), .STORE (2, r 6, r 11, 2)⟩,
   ⟨58, .base 0x01056383, .LOAD (16, r 10, r 7, true, 4), .LOAD (16, r 10, r 7, true, 4)⟩,
   ⟨62, .base 0x0075a223, .STORE (4, r 7, r 11, 4), .STORE (4, r 7, r 11, 4)⟩,
   ⟨66, .compressed 0x43c1, .C_LI (16, r 7), .ITYPE (16, r 0, r 7, .ADDI)⟩,
   ⟨68, .base 0x00763023, .STORE (0, r 7, r 12, 8), .STORE (0, r 7, r 12, 8)⟩,
   ⟨72, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨74, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨76, .compressed 0x43a9, .C_LI (10, r 7), .ITYPE (10, r 0, r 7, .ADDI)⟩,
   ⟨78, .base 0x00759023, .STORE (0, r 7, r 11, 2), .STORE (0, r 7, r 11, 2)⟩,
   ⟨82, .base 0x00659123, .STORE (2, r 6, r 11, 2), .STORE (2, r 6, r 11, 2)⟩,
   ⟨86, .base 0x01053383, .LOAD (16, r 10, r 7, false, 8), .LOAD (16, r 10, r 7, false, 8)⟩,
   ⟨90, .base 0x01853e03, .LOAD (24, r 10, r 28, false, 8), .LOAD (24, r 10, r 28, false, 8)⟩,
   ⟨94, .base 0x0075b423, .STORE (8, r 7, r 11, 8), .STORE (8, r 7, r 11, 8)⟩,
   ⟨98, .base 0x01c5b823, .STORE (16, r 28, r 11, 8), .STORE (16, r 28, r 11, 8)⟩,
   ⟨102, .compressed 0x43f1, .C_LI (28, r 7), .ITYPE (28, r 0, r 7, .ADDI)⟩,
   ⟨104, .base 0x00763023, .STORE (0, r 7, r 12, 8), .STORE (0, r 7, r 12, 8)⟩,
   ⟨108, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨110, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def path (v6 : Bool) : List Nat :=
  List.range 13 ++ if v6 then List.range' 22 11 else List.range' 13 9

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SLLI (imm, rd) => some (execute_C_SLLI imm rd)
  | inst => Libp2p.ShellSize.RISCV64.expand inst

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

-- A four-byte fetch of the final compressed return may also read its unused upper half.
def executableExtent : Nat := 114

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
    match site.scalar with
    | .LOAD (offset, _, _, _, width) =>
      (s.regs.get? .x10).map fun p => (p + sign_extend (m := 64) offset, width)
    | .STORE (offset, _, src, width) =>
      (if (match src with | .Regidx number => number) = 12#5 then s.regs.get? .x12 else s.regs.get? .x11).map fun p => (p + sign_extend (m := 64) offset, width)
    | _ => none⟩

def siteAt (index : Fin 33) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 33) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 33) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 33) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 33) (s : Machine)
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

end Libp2p.ShellSockaddr.RISCV64
