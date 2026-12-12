import Models.ShellSizeRISCV64

noncomputable section

namespace Libp2p.QStreamOf.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Exact instructions reached by the linked RV64 leaf. -/
def sites : List Site :=
  [⟨0, .compressed 0x618c, .C_LD (0, c 3, c 3), .LOAD (0, r 11, r 11, false, 8)⟩,
   ⟨2, .base 0x02059693, .SHIFTIOP (32, r 11, r 13, .SLLI), .SHIFTIOP (32, r 11, r 13, .SLLI)⟩,
   ⟨6, .compressed 0x9281, .C_SRLI (32, c 5), .SHIFTIOP (32, r 13, r 13, .SRLI)⟩,
   ⟨8, .base 0x52853703, .LOAD (1320, r 10, r 14, false, 8), .LOAD (1320, r 10, r 14, false, 8)⟩,
   ⟨12, .base 0x02e6fa63, .BTYPE (52, r 14, r 13, .BGEU), .BTYPE (52, r 14, r 13, .BGEU)⟩,
   ⟨16, .base 0x5d053783, .LOAD (1488, r 10, r 15, false, 8), .LOAD (1488, r 10, r 15, false, 8)⟩,
   ⟨20, .compressed 0x97aa, .C_ADD (r 15, r 10), .RTYPE (r 10, r 15, r 15, .ADD)⟩,
   ⟨22, .compressed 0x068a, .C_SLLI (2, r 13), .SHIFTIOP (2, r 13, r 13, .SLLI)⟩,
   ⟨24, .compressed 0x97b6, .C_ADD (r 15, r 13), .RTYPE (r 13, r 15, r 15, .ADD)⟩,
   ⟨26, .base 0x0007e683, .LOAD (0, r 15, r 13, true, 4), .LOAD (0, r 15, r 13, true, 4)⟩,
   ⟨30, .base 0x02e6f163, .BTYPE (34, r 14, r 13, .BGEU), .BTYPE (34, r 14, r 13, .BGEU)⟩,
   ⟨34, .base 0x52053703, .LOAD (1312, r 10, r 14, false, 8), .LOAD (1312, r 10, r 14, false, 8)⟩,
   ⟨38, .base 0x17000793, .ITYPE (368, r 0, r 15, .ADDI), .ITYPE (368, r 0, r 15, .ADDI)⟩,
   ⟨42, .base 0x02f686b3, .MUL (r 15, r 13, r 13, ⟨.Low, .Signed, .Signed⟩), .MUL (r 15, r 13, r 13, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨46, .compressed 0x96ba, .C_ADD (r 13, r 14), .RTYPE (r 14, r 13, r 13, .ADD)⟩,
   ⟨48, .base 0x00d50733, .RTYPE (r 13, r 10, r 14, .ADD), .RTYPE (r 13, r 10, r 14, .ADD)⟩,
   ⟨52, .base 0x00476783, .LOAD (4, r 14, r 15, true, 4), .LOAD (4, r 14, r 15, true, 4)⟩,
   ⟨56, .compressed 0xc781, .C_BEQZ (4, c 7), .BTYPE (8, r 0, r 15, .BEQ)⟩,
   ⟨58, .compressed 0x6b1c, .C_LD (2, c 6, c 7), .LOAD (16, r 14, r 15, false, 8)⟩,
   ⟨60, .base 0x00b78363, .BTYPE (6, r 11, r 15, .BEQ), .BTYPE (6, r 11, r 15, .BEQ)⟩,
   ⟨64, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨66, .compressed 0xe214, .C_SD (0, c 4, c 5), .STORE (0, r 13, r 12, 8)⟩,
   ⟨68, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨70, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_SD (imm, dst, src) => some (execute_C_SD imm dst src)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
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
def executableExtent : Nat := 74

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
    | 8 => (s.regs.get? .x10).map fun p => (false, p + 1320#64, 8)
    | 16 => (s.regs.get? .x10).map fun p => (false, p + 1488#64, 8)
    | 26 => (s.regs.get? .x15).map fun p => (false, p, 4)
    | 34 => (s.regs.get? .x10).map fun p => (false, p + 1312#64, 8)
    | 52 => (s.regs.get? .x14).map fun p => (false, p + 4#64, 4)
    | 58 => (s.regs.get? .x14).map fun p => (false, p + 16#64, 8)
    | 66 => (s.regs.get? .x12).map fun p => (true, p, 8)
    | _ => none⟩

def siteAt (index : Fin 24) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 24) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 24) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 24) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 24) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 24) (s : Machine) (target : BitVec 64) : Machine :=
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

end Libp2p.QStreamOf.RISCV64
