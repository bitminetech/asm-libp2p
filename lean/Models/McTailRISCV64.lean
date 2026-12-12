import Models.WakeAtRISCV64

noncomputable section

namespace Libp2p.McTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact instructions reached by the linked RV64 leaf. -/
def sites : List Site :=
  [⟨0, .base 0x61053603, .LOAD (1552, r 10, r 12, false, 8), .LOAD (1552, r 10, r 12, false, 8)⟩,
   ⟨4, .base 0x60853683, .LOAD (1544, r 10, r 13, false, 8), .LOAD (1544, r 10, r 13, false, 8)⟩,
   ⟨8, .base 0x57853703, .LOAD (1400, r 10, r 14, false, 8), .LOAD (1400, r 10, r 14, false, 8)⟩,
   ⟨12, .compressed 0x8e91, .C_SUB (c 5, c 4), .RTYPE (r 12, r 13, r 13, .SUB)⟩,
   ⟨14, .base 0x43f6d793, .SHIFTIOP (63, r 13, r 15, .SRAI), .SHIFTIOP (63, r 13, r 15, .SRAI)⟩,
   ⟨18, .compressed 0x8ff9, .C_AND (c 7, c 6), .RTYPE (r 14, r 15, r 15, .AND)⟩,
   ⟨20, .compressed 0x96be, .C_ADD (r 13, r 15), .RTYPE (r 15, r 13, r 13, .ADD)⟩,
   ⟨22, .base 0x57053703, .LOAD (1392, r 10, r 14, false, 8), .LOAD (1392, r 10, r 14, false, 8)⟩,
   ⟨26, .base 0x58853783, .LOAD (1416, r 10, r 15, false, 8), .LOAD (1416, r 10, r 15, false, 8)⟩,
   ⟨30, .base 0x02f687b3, .MUL (r 15, r 13, r 15, ⟨.Low, .Signed, .Signed⟩),
     .MUL (r 15, r 13, r 15, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨34, .compressed 0x973e, .C_ADD (r 14, r 15), .RTYPE (r 15, r 14, r 14, .ADD)⟩,
   ⟨36, .base 0x40c00633, .RTYPE (r 12, r 0, r 12, .SUB), .RTYPE (r 12, r 0, r 12, .SUB)⟩,
   ⟨40, .compressed 0x967d, .C_SRAI (63, c 4), .SHIFTIOP (63, r 12, r 12, .SRAI)⟩,
   ⟨42, .compressed 0x8f71, .C_AND (c 6, c 4), .RTYPE (r 12, r 14, r 14, .AND)⟩,
   ⟨44, .compressed 0x8ef1, .C_AND (c 5, c 4), .RTYPE (r 12, r 13, r 13, .AND)⟩,
   ⟨46, .compressed 0xe198, .C_SD (0, c 3, c 6), .STORE (0, r 14, r 11, 8)⟩,
   ⟨48, .compressed 0xe594, .C_SD (1, c 3, c 5), .STORE (8, r 13, r 11, 8)⟩,
   ⟨50, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨52, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SRAI (imm, dst) => some (execute_C_SRAI imm dst)
  | .C_SUB (dst, src) => some (execute_C_SUB dst src)
  | .C_AND (dst, src) => some (execute_C_AND dst src)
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
def executableExtent : Nat := 56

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
    | 0 => (s.regs.get? .x10).map fun p => (p + 1552#64, 8)
    | 4 => (s.regs.get? .x10).map fun p => (p + 1544#64, 8)
    | 8 => (s.regs.get? .x10).map fun p => (p + 1400#64, 8)
    | 22 => (s.regs.get? .x10).map fun p => (p + 1392#64, 8)
    | 26 => (s.regs.get? .x10).map fun p => (p + 1416#64, 8)
    | 46 => (s.regs.get? .x11).map fun p => (p, 8)
    | 48 => (s.regs.get? .x11).map fun p => (p + 8#64, 8)
    | _ => none⟩

def siteAt (index : Fin 19) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 19) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 19) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 19) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 19) (s : Machine)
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

end Libp2p.McTail.RISCV64
