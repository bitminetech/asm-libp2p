import Models.ShellSizeRISCV64

noncomputable section

namespace Libp2p.Hash.RISCV64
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
   ⟨2, .base 0xffcbf6b7, .UTYPE (0xffcbf, r 13, .LUI), .UTYPE (0xffcbf, r 13, .LUI)⟩,
   ⟨6, .base 0x29d68693, .ITYPE (0x29d, r 13, r 13, .ADDI), .ITYPE (0x29d, r 13, r 13, .ADDI)⟩,
   ⟨10, .compressed 0x06ba, .C_SLLI (14, r 13), .SHIFTIOP (14, r 13, r 13, .SLLI)⟩,
   ⟨12, .base 0x92168693, .ITYPE (0x921, r 13, r 13, .ADDI), .ITYPE (0x921, r 13, r 13, .ADDI)⟩,
   ⟨16, .compressed 0x06b6, .C_SLLI (13, r 13), .SHIFTIOP (13, r 13, r 13, .SLLI)⟩,
   ⟨18, .base 0x11168693, .ITYPE (0x111, r 13, r 13, .ADDI), .ITYPE (0x111, r 13, r 13, .ADDI)⟩,
   ⟨22, .compressed 0x06b6, .C_SLLI (13, r 13), .SHIFTIOP (13, r 13, r 13, .SLLI)⟩,
   ⟨24, .base 0x32568693, .ITYPE (0x325, r 13, r 13, .ADDI), .ITYPE (0x325, r 13, r 13, .ADDI)⟩,
   ⟨28, .compressed 0x4705, .C_LI (1, r 14), .ITYPE (1, r 0, r 14, .ADDI)⟩,
   ⟨30, .compressed 0x1722, .C_SLLI (40, r 14), .SHIFTIOP (40, r 14, r 14, .SLLI)⟩,
   ⟨32, .base 0x1b370713, .ITYPE (0x1b3, r 14, r 14, .ADDI), .ITYPE (0x1b3, r 14, r 14, .ADDI)⟩,
   ⟨36, .compressed 0xc989, .C_BEQZ (9, c 3), .BTYPE (18, r 0, r 11, .BEQ)⟩,
   ⟨38, .base 0x00054783, .LOAD (0, r 10, r 15, true, 1), .LOAD (0, r 10, r 15, true, 1)⟩,
   ⟨42, .compressed 0x8ebd, .C_XOR (c 5, c 7), .RTYPE (r 15, r 13, r 13, .XOR)⟩,
   ⟨44, .base 0x02e686b3, .MUL (r 14, r 13, r 13, ⟨.Low, .Signed, .Signed⟩), .MUL (r 14, r 13, r 13, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨48, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨50, .compressed 0x15fd, .C_ADDI (-1, r 11), .ITYPE (-1, r 11, r 11, .ADDI)⟩,
   ⟨52, .compressed 0xbfc5, .C_J (-8), .JAL (-16, r 0)⟩,
   ⟨54, .compressed 0xe214, .C_SD (0, c 4, c 5), .STORE (0, r 13, r 12, 8)⟩,
   ⟨56, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨58, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_XOR (dst, src) => some (execute_C_XOR dst src)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | .C_J offset => some (execute_C_J offset)
  | i => Libp2p.ShellSize.RISCV64.expand i

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => Libp2p.ShellSize.RISCV64.executeScalar scalar
  | _ => Libp2p.ShellSize.RISCV64.executeScalar i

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
def executableExtent : Nat := 62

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
    | 38 => (s.regs.get? .x10).map fun p => (false, p, 1)
    | 54 => (s.regs.get? .x12).map fun p => (true, p, 8)
    | _ => none ⟩

def siteAt (index : Fin 22) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 22) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 22) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 22) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 22) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

def jumpAdvanced (base : BitVec 64) (index : Fin 22) (s : Machine) (target : BitVec 64) : Machine :=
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

end Libp2p.Hash.RISCV64
