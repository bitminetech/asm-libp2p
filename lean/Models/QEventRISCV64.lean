import Models.ShellSizeRISCV64

noncomputable section

namespace Libp2p.QEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact instructions reached by the linked RV64 leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x6194, .C_LD (0, c 3, c 5), .LOAD (0, r 11, r 13, false, 8)⟩,
   ⟨2, .compressed 0x6598, .C_LD (1, c 3, c 6), .LOAD (8, r 11, r 14, false, 8)⟩,
   ⟨4, .compressed 0x611c, .C_LD (0, c 2, c 7), .LOAD (0, r 10, r 15, false, 8)⟩,
   ⟨6, .base 0x01053803, .LOAD (16, r 10, r 16, false, 8), .LOAD (16, r 10, r 16, false, 8)⟩,
   ⟨10, .compressed 0x17a1, .C_ADDI (-24, r 15), .ITYPE (-24, r 15, r 15, .ADDI)⟩,
   ⟨12, .base 0x410787b3, .RTYPE (r 16, r 15, r 15, .SUB), .RTYPE (r 16, r 15, r 15, .SUB)⟩,
   ⟨16, .base 0x02e7e563, .BTYPE (42, r 14, r 15, .BLTU), .BTYPE (42, r 14, r 15, .BLTU)⟩,
   ⟨20, .base 0x01880893, .ITYPE (24, r 16, r 17, .ADDI), .ITYPE (24, r 16, r 17, .ADDI)⟩,
   ⟨24, .base 0x011502b3, .RTYPE (r 17, r 10, r 5, .ADD), .RTYPE (r 17, r 10, r 5, .ADD)⟩,
   ⟨28, .compressed 0x983a, .C_ADD (r 16, r 14), .RTYPE (r 14, r 16, r 16, .ADD)⟩,
   ⟨30, .base 0x01053823, .STORE (16, r 16, r 10, 8), .STORE (16, r 16, r 10, 8)⟩,
   ⟨34, .base 0x00e28333, .RTYPE (r 14, r 5, r 6, .ADD), .RTYPE (r 14, r 5, r 6, .ADD)⟩,
   ⟨38, .base 0xfe033c23, .STORE (-8, r 0, r 6, 8), .STORE (-8, r 0, r 6, 8)⟩,
   ⟨42, .base 0x00e2b023, .STORE (0, r 14, r 5, 8), .STORE (0, r 14, r 5, 8)⟩,
   ⟨46, .base 0x00d2b423, .STORE (8, r 13, r 5, 8), .STORE (8, r 13, r 5, 8)⟩,
   ⟨50, .base 0x01163023, .STORE (0, r 17, r 12, 8), .STORE (0, r 17, r 12, 8)⟩,
   ⟨54, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨56, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨58, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨60, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_SD (imm, dst, src) => some (execute_C_SD imm dst src)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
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
def executableExtent : Nat := 64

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
    | 0 => (s.regs.get? .x11).map fun p => (false, p, 8)
    | 2 => (s.regs.get? .x11).map fun p => (false, p + 8#64, 8)
    | 4 => (s.regs.get? .x10).map fun p => (false, p, 8)
    | 6 => (s.regs.get? .x10).map fun p => (false, p + 16#64, 8)
    | 30 => (s.regs.get? .x10).map fun p => (true, p + 16#64, 8)
    | 38 => (s.regs.get? .x6).map fun p => (true, p - 8#64, 8)
    | 42 => (s.regs.get? .x5).map fun p => (true, p, 8)
    | 46 => (s.regs.get? .x5).map fun p => (true, p + 8#64, 8)
    | 50 => (s.regs.get? .x12).map fun p => (true, p, 8)
    | _ => none⟩

def siteAt (index : Fin 20) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 20) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 20) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 20) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 20) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 20) (s : Machine) (target : BitVec 64) : Machine :=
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

end Libp2p.QEvent.RISCV64
