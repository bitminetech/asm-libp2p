import Models.WakeAtRISCV64

noncomputable section

namespace Libp2p.BackoffSecs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x0032d313, .SHIFTIOP (3, r 5, r 6, .SRLI), .SHIFTIOP (3, r 5, r 6, .SRLI)⟩,
   ⟨8, .base 0x106253b7, .UTYPE (0x10625, r 7, .LUI), .UTYPE (0x10625, r 7, .LUI)⟩,
   ⟨12, .base 0xdd338393, .ITYPE (0xdd3, r 7, r 7, .ADDI), .ITYPE (0xdd3, r 7, r 7, .ADDI)⟩,
   ⟨16, .compressed 0x03be, .C_SLLI (15, r 7), .SHIFTIOP (15, r 7, r 7, .SLLI)⟩,
   ⟨18, .base 0x8d538393, .ITYPE (0x8d5, r 7, r 7, .ADDI), .ITYPE (0x8d5, r 7, r 7, .ADDI)⟩,
   ⟨22, .compressed 0x03ca, .C_SLLI (18, r 7), .SHIFTIOP (18, r 7, r 7, .SLLI)⟩,
   ⟨24, .base 0x80038393, .ITYPE (0x800, r 7, r 7, .ADDI), .ITYPE (0x800, r 7, r 7, .ADDI)⟩,
   ⟨28, .base 0xfcf38393, .ITYPE (0xfcf, r 7, r 7, .ADDI), .ITYPE (0xfcf, r 7, r 7, .ADDI)⟩,
   ⟨32, .base 0x02733333, .MUL (r 7, r 6, r 6, ⟨.High, .Unsigned, .Unsigned⟩), .MUL (r 7, r 6, r 6, ⟨.High, .Unsigned, .Unsigned⟩)⟩,
   ⟨36, .base 0x00435313, .SHIFTIOP (4, r 6, r 6, .SRLI), .SHIFTIOP (4, r 6, r 6, .SRLI)⟩,
   ⟨40, .base 0x3e800393, .ITYPE (1000, r 0, r 7, .ADDI), .ITYPE (1000, r 0, r 7, .ADDI)⟩,
   ⟨44, .base 0x027303b3, .MUL (r 7, r 6, r 7, ⟨.Low, .Signed, .Signed⟩), .MUL (r 7, r 6, r 7, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨48, .base 0x0053b3b3, .RTYPE (r 5, r 7, r 7, .SLTU), .RTYPE (r 5, r 7, r 7, .SLTU)⟩,
   ⟨52, .compressed 0x931e, .C_ADD (r 6, r 7), .RTYPE (r 7, r 6, r 6, .ADD)⟩,
   ⟨54, .base 0x0065b023, .STORE (0, r 6, r 11, 8), .STORE (0, r 6, r 11, 8)⟩,
   ⟨58, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨60, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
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
def executableExtent : Nat := 64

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
    | 0 => (s.regs.get? .x10).map fun p => (p, 8)
    | 54 => (s.regs.get? .x11).map fun p => (p, 8)
    | _ => none⟩

def siteAt (index : Fin 18) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 18) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 18) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 18) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 18) (s : Machine)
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

end Libp2p.BackoffSecs.RISCV64
