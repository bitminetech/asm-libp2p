import Models.ShellSizeRISCV64

noncomputable section

namespace Libp2p.MuxRst.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact instructions reached by the linked RV64 leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x6110, .C_LD (0, c 2, c 4), .LOAD (0, r 10, r 12, false, 8)⟩,
   ⟨2, .compressed 0x4699, .C_LI (6, r 13), .ITYPE (6, r 0, r 13, .ADDI)⟩,
   ⟨4, .base 0x00d67c63, .BTYPE (24, r 13, r 12, .BGEU), .BTYPE (24, r 13, r 12, .BGEU)⟩,
   ⟨8, .base 0x0005e583, .LOAD (0, r 11, r 11, true, 4), .LOAD (0, r 11, r 11, true, 4)⟩,
   ⟨12, .base 0x00850693, .ITYPE (8, r 10, r 13, .ADDI), .ITYPE (8, r 10, r 13, .ADDI)⟩,
   ⟨16, .base 0x00261713, .SHIFTIOP (2, r 12, r 14, .SLLI), .SHIFTIOP (2, r 12, r 14, .SLLI)⟩,
   ⟨20, .compressed 0x96ba, .C_ADD (r 13, r 14), .RTYPE (r 14, r 13, r 13, .ADD)⟩,
   ⟨22, .compressed 0xc28c, .C_SW (0, c 5, c 3), .STORE (0, r 11, r 13, 4)⟩,
   ⟨24, .compressed 0x0605, .C_ADDI (1, r 12), .ITYPE (1, r 12, r 12, .ADDI)⟩,
   ⟨26, .compressed 0xe110, .C_SD (0, c 2, c 4), .STORE (0, r 12, r 10, 8)⟩,
   ⟨28, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨30, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SW (imm, dst, src) => some (execute_C_SW imm dst src)
  | .C_SD (imm, dst, src) => some (execute_C_SD imm dst src)
  | i => Libp2p.ShellSize.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | i => Libp2p.ShellSize.RISCV64.executeScalar i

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
def executableExtent : Nat := 34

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

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.offset with
    | 0 => (s.regs.get? .x10).map fun p => (false, p, 8)
    | 8 => (s.regs.get? .x11).map fun p => (false, p, 4)
    | 22 => (s.regs.get? .x13).map fun p => (true, p, 4)
    | 26 => (s.regs.get? .x10).map fun p => (true, p, 8)
    | _ => none⟩

def siteAt (index : Fin 12) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 12) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 12) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 12) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 12) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 12) (s : Machine) (target : BitVec 64) : Machine :=
  finishAt (put (prepared base index s) .nextPC target) target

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

end Libp2p.MuxRst.RISCV64
