import Models.ShellSizeRISCV64

noncomputable section

namespace Libp2p.QConnOf.RISCV64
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
   ⟨8, .base 0x51853703, .LOAD (1304, r 10, r 14, false, 8), .LOAD (1304, r 10, r 14, false, 8)⟩,
   ⟨12, .base 0x04e6f263, .BTYPE (68, r 14, r 13, .BGEU), .BTYPE (68, r 14, r 13, .BGEU)⟩,
   ⟨16, .base 0x5d853783, .LOAD (1496, r 10, r 15, false, 8), .LOAD (1496, r 10, r 15, false, 8)⟩,
   ⟨20, .compressed 0x97aa, .C_ADD (r 15, r 10), .RTYPE (r 10, r 15, r 15, .ADD)⟩,
   ⟨22, .compressed 0x068a, .C_SLLI (2, r 13), .SHIFTIOP (2, r 13, r 13, .SLLI)⟩,
   ⟨24, .compressed 0x97b6, .C_ADD (r 15, r 13), .RTYPE (r 13, r 15, r 15, .ADD)⟩,
   ⟨26, .base 0x0007e783, .LOAD (0, r 15, r 15, true, 4), .LOAD (0, r 15, r 15, true, 4)⟩,
   ⟨30, .base 0x02e7f963, .BTYPE (50, r 14, r 15, .BGEU), .BTYPE (50, r 14, r 15, .BGEU)⟩,
   ⟨34, .base 0x51053803, .LOAD (1296, r 10, r 16, false, 8), .LOAD (1296, r 10, r 16, false, 8)⟩,
   ⟨38, .base 0x69000893, .ITYPE (1680, r 0, r 17, .ADDI), .ITYPE (1680, r 0, r 17, .ADDI)⟩,
   ⟨42, .base 0x031787b3, .MUL (r 17, r 15, r 15, ⟨.Low, .Signed, .Signed⟩), .MUL (r 17, r 15, r 15, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨46, .compressed 0x983e, .C_ADD (r 16, r 15), .RTYPE (r 15, r 16, r 16, .ADD)⟩,
   ⟨48, .base 0x010508b3, .RTYPE (r 16, r 10, r 17, .ADD), .RTYPE (r 16, r 10, r 17, .ADD)⟩,
   ⟨52, .base 0x0048e283, .LOAD (4, r 17, r 5, true, 4), .LOAD (4, r 17, r 5, true, 4)⟩,
   ⟨56, .base 0x00028c63, .BTYPE (24, r 0, r 5, .BEQ), .BTYPE (24, r 0, r 5, .BEQ)⟩,
   ⟨60, .base 0x0088b283, .LOAD (8, r 17, r 5, false, 8), .LOAD (8, r 17, r 5, false, 8)⟩,
   ⟨64, .base 0x4002f293, .ITYPE (1024, r 5, r 5, .ANDI), .ITYPE (1024, r 5, r 5, .ANDI)⟩,
   ⟨68, .base 0x00028663, .BTYPE (12, r 0, r 5, .BEQ), .BTYPE (12, r 0, r 5, .BEQ)⟩,
   ⟨72, .base 0x6808b283, .LOAD (1664, r 17, r 5, false, 8), .LOAD (1664, r 17, r 5, false, 8)⟩,
   ⟨76, .base 0x00b28363, .BTYPE (6, r 11, r 5, .BEQ), .BTYPE (6, r 11, r 5, .BEQ)⟩,
   ⟨80, .compressed 0x4801, .C_LI (0, r 16), .ITYPE (0, r 0, r 16, .ADDI)⟩,
   ⟨82, .base 0x01063023, .STORE (0, r 16, r 12, 8), .STORE (0, r 16, r 12, 8)⟩,
   ⟨86, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨88, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | i => Libp2p.ShellSize.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .LOAD (disp, src, dst, sign, width) => execute_LOAD disp src dst sign width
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
def executableExtent : Nat := 92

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
    | 8 => (s.regs.get? .x10).map fun p => (false, p + 1304#64, 8)
    | 16 => (s.regs.get? .x10).map fun p => (false, p + 1496#64, 8)
    | 26 => (s.regs.get? .x15).map fun p => (false, p, 4)
    | 34 => (s.regs.get? .x10).map fun p => (false, p + 1296#64, 8)
    | 52 => (s.regs.get? .x17).map fun p => (false, p + 4#64, 4)
    | 60 => (s.regs.get? .x17).map fun p => (false, p + 8#64, 8)
    | 72 => (s.regs.get? .x17).map fun p => (false, p + 1664#64, 8)
    | 82 => (s.regs.get? .x12).map fun p => (true, p, 8)
    | _ => none⟩

def siteAt (index : Fin 27) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 27) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 27) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 27) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 27) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 27) (s : Machine) (target : BitVec 64) : Machine :=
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

end Libp2p.QConnOf.RISCV64
