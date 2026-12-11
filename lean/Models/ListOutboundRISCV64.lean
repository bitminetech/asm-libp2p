import Models.WakeAtRISCV64

noncomputable section

namespace Libp2p.ListOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private def multiply : instruction :=
  .MUL (r 12, r 10, r 10,
    { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })

/-- Exact instruction sites reached by the linked RV64 leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x618c, .C_LD (0, c 3, c 3), .LOAD (0, r 11, r 11, false, 8)⟩,
   ⟨2, .compressed 0x058a, .C_SLLI (2, r 11), .SHIFTIOP (2, r 11, r 11, .SLLI)⟩,
   ⟨4, .compressed 0x952e, .C_ADD (r 10, r 11), .RTYPE (r 11, r 10, r 10, .ADD)⟩,
   ⟨6, .base 0x00056503, .LOAD (0, r 10, r 10, true, 4), .LOAD (0, r 10, r 10, true, 4)⟩,
   ⟨10, .base 0x53063583, .LOAD (1328, r 12, r 11, false, 8), .LOAD (1328, r 12, r 11, false, 8)⟩,
   ⟨14, .compressed 0x95b2, .C_ADD (r 11, r 12), .RTYPE (r 12, r 11, r 11, .ADD)⟩,
   ⟨16, .base 0x0b800613, .ITYPE (184, r 0, r 12, .ADDI), .ITYPE (184, r 0, r 12, .ADDI)⟩,
   ⟨20, .base 0x02c50533, multiply, multiply⟩,
   ⟨24, .compressed 0x952e, .C_ADD (r 10, r 11), .RTYPE (r 11, r 10, r 10, .ADD)⟩,
   ⟨26, .compressed 0x6528, .C_LD (9, c 2, c 2), .LOAD (72, r 10, r 10, false, 8)⟩,
   ⟨28, .compressed 0x8905, .C_ANDI (1, c 2), .ITYPE (1, r 10, r 10, .ANDI)⟩,
   ⟨30, .compressed 0xe288, .C_SD (0, c 5, c 2), .STORE (0, r 10, r 13, 8)⟩,
   ⟨32, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨34, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_ANDI (imm, dst) => some (execute_C_ANDI imm dst)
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
def executableExtent : Nat := 38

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
    | 0 => (s.regs.get? .x11).map fun p => (p, 8)
    | 6 => (s.regs.get? .x10).map fun p => (p, 4)
    | 10 => (s.regs.get? .x12).map fun p => (p + 1328#64, 8)
    | 26 => (s.regs.get? .x10).map fun p => (p + 72#64, 8)
    | 30 => (s.regs.get? .x13).map fun p => (p, 8)
    | _ => none⟩

def siteAt (index : Fin 14) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 14) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 14) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 14) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 14) (s : Machine)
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

end Libp2p.ListOutbound.RISCV64
