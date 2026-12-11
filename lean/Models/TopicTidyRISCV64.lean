import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.TopicTidy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Scalar and compressed instructions reached by the Linux RV64 leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x650c, .C_LD (1, c 2, c 3), .LOAD (8, r 10, r 11, false, 8)⟩,
   ⟨2, .base 0x13853603, .LOAD (312, r 10, r 12, false, 8), .LOAD (312, r 10, r 12, false, 8)⟩,
   ⟨6, .compressed 0x8dd1, .C_OR (c 3, c 4), .RTYPE (r 12, r 11, r 11, .OR)⟩,
   ⟨8, .base 0x12053603, .LOAD (288, r 10, r 12, false, 8), .LOAD (288, r 10, r 12, false, 8)⟩,
   ⟨12, .compressed 0x8dd1, .C_OR (c 3, c 4), .RTYPE (r 12, r 11, r 11, .OR)⟩,
   ⟨14, .base 0x12853603, .LOAD (296, r 10, r 12, false, 8), .LOAD (296, r 10, r 12, false, 8)⟩,
   ⟨18, .compressed 0x8dd1, .C_OR (c 3, c 4), .RTYPE (r 12, r 11, r 11, .OR)⟩,
   ⟨20, .compressed 0xe199, .C_BNEZ (3, c 3), .BTYPE (6, r 0, r 11, .BNE)⟩,
   ⟨22, .base 0x00053023, .STORE (0, r 0, r 10, 8), .STORE (0, r 0, r 10, 8)⟩,
   ⟨26, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨28, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_OR (rhs, lhs) => some (execute_C_OR rhs lhs)
  | .C_BNEZ (offset, source) => some (execute_C_BNEZ offset source)
  | other => Libp2p.GsReady.RISCV64.expand other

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

def executableExtent : Nat := 32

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
    | .STORE (offset, _, _, width) =>
      (s.regs.get? .x10).map fun p => (p + sign_extend (m := 64) offset, width)
    | _ => none⟩

def siteAt (index : Fin 11) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 11) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 11) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 11) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 11) (s : Machine)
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

end Libp2p.TopicTidy.RISCV64
