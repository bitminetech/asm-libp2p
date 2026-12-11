import Models.ShellSockaddrRISCV64
import Reference.ShellAddress

noncomputable section

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x0005e283, .LOAD (0, r 11, r 5, true, 4), .LOAD (0, r 11, r 5, true, 4)⟩,
   ⟨4, .compressed 0x4341, .C_LI (16, r 6), .ITYPE (16, r 0, r 6, .ADDI)⟩,
   ⟨6, .base 0x02628c63, .BTYPE (56, r 6, r 5, .BEQ), .BTYPE (56, r 6, r 5, .BEQ)⟩,
   ⟨10, .compressed 0x4371, .C_LI (28, r 6), .ITYPE (28, r 0, r 6, .ADDI)⟩,
   ⟨12, .base 0x06629963, .BTYPE (114, r 6, r 5, .BNE), .BTYPE (114, r 6, r 5, .BNE)⟩,
   ⟨16, .base 0x00055283, .LOAD (0, r 10, r 5, true, 2), .LOAD (0, r 10, r 5, true, 2)⟩,
   ⟨20, .compressed 0x4329, .C_LI (10, r 6), .ITYPE (10, r 0, r 6, .ADDI)⟩,
   ⟨22, .base 0x06629463, .BTYPE (104, r 6, r 5, .BNE), .BTYPE (104, r 6, r 5, .BNE)⟩,
   ⟨26, .base 0x00853383, .LOAD (8, r 10, r 7, false, 8), .LOAD (8, r 10, r 7, false, 8)⟩,
   ⟨30, .base 0x01053e03, .LOAD (16, r 10, r 28, false, 8), .LOAD (16, r 10, r 28, false, 8)⟩,
   ⟨34, .base 0x02039863, .BTYPE (48, r 0, r 7, .BNE), .BTYPE (48, r 0, r 7, .BNE)⟩,
   ⟨38, .base 0x020e1e93, .SHIFTIOP (32, r 28, r 29, .SLLI), .SHIFTIOP (32, r 28, r 29, .SLLI)⟩,
   ⟨42, .base 0x020ede93, .SHIFTIOP (32, r 29, r 29, .SRLI), .SHIFTIOP (32, r 29, r 29, .SRLI)⟩,
   ⟨46, .base 0x0fffff37, .UTYPE (65535, r 30, .LUI), .UTYPE (65535, r 30, .LUI)⟩,
   ⟨50, .compressed 0x0f12, .C_SLLI (4, r 30), .SHIFTIOP (4, r 30, r 30, .SLLI)⟩,
   ⟨52, .base 0x01ee9f63, .BTYPE (30, r 30, r 29, .BNE), .BTYPE (30, r 30, r 29, .BNE)⟩,
   ⟨56, .base 0x020e5393, .SHIFTIOP (32, r 28, r 7, .SRLI), .SHIFTIOP (32, r 28, r 7, .SRLI)⟩,
   ⟨60, .compressed 0xa801, .C_J 8, .JAL (16, r 0)⟩,
   ⟨62, .base 0x00055283, .LOAD (0, r 10, r 5, true, 2), .LOAD (0, r 10, r 5, true, 2)⟩,
   ⟨66, .compressed 0x4309, .C_LI (2, r 6), .ITYPE (2, r 0, r 6, .ADDI)⟩,
   ⟨68, .base 0x02629d63, .BTYPE (58, r 6, r 5, .BNE), .BTYPE (58, r 6, r 5, .BNE)⟩,
   ⟨72, .base 0x00456383, .LOAD (4, r 10, r 7, true, 4), .LOAD (4, r 10, r 7, true, 4)⟩,
   ⟨76, .compressed 0x4e01, .C_LI (0, r 28), .ITYPE (0, r 0, r 28, .ADDI)⟩,
   ⟨78, .compressed 0x4291, .C_LI (4, r 5), .ITYPE (4, r 0, r 5, .ADDI)⟩,
   ⟨80, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨82, .compressed 0x4299, .C_LI (6, r 5), .ITYPE (6, r 0, r 5, .ADDI)⟩,
   ⟨84, .base 0x00255303, .LOAD (2, r 10, r 6, true, 2), .LOAD (2, r 10, r 6, true, 2)⟩,
   ⟨88, .base 0x0ff37e93, .ITYPE (255, r 6, r 29, .ANDI), .ITYPE (255, r 6, r 29, .ANDI)⟩,
   ⟨92, .compressed 0x0ea2, .C_SLLI (8, r 29), .SHIFTIOP (8, r 29, r 29, .SLLI)⟩,
   ⟨94, .base 0x00835313, .SHIFTIOP (8, r 6, r 6, .SRLI), .SHIFTIOP (8, r 6, r 6, .SRLI)⟩,
   ⟨98, .base 0x0ff37313, .ITYPE (255, r 6, r 6, .ANDI), .ITYPE (255, r 6, r 6, .ANDI)⟩,
   ⟨102, .base 0x01d36333, .RTYPE (r 29, r 6, r 6, .OR), .RTYPE (r 29, r 6, r 6, .OR)⟩,
   ⟨106, .base 0x00563023, .STORE (0, r 5, r 12, 8), .STORE (0, r 5, r 12, 8)⟩,
   ⟨110, .base 0x00663423, .STORE (8, r 6, r 12, 8), .STORE (8, r 6, r 12, 8)⟩,
   ⟨114, .base 0x00763823, .STORE (16, r 7, r 12, 8), .STORE (16, r 7, r 12, 8)⟩,
   ⟨118, .base 0x01c63c23, .STORE (24, r 28, r 12, 8), .STORE (24, r 28, r 12, 8)⟩,
   ⟨122, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨124, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨126, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨128, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def path : PathKind → List Nat
  | .invalidExtent => List.range 5 ++ [38,39]
  | .invalidIPv4 => [0,1,2,18,19,20,38,39]
  | .invalidIPv6 => List.range 8 ++ [38,39]
  | .ipv4 => [0,1,2] ++ List.range' 18 7 ++ List.range' 26 12
  | .ipv6Nonzero => List.range 11 ++ List.range' 25 13
  | .ipv6Other => List.range 16 ++ List.range' 25 13
  | .mapped => List.range 18 ++ [22,23,24] ++ List.range' 26 12

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand : instruction → Option ExecutionResult
  | .C_J imm => some (execute_C_J imm)
  | inst => Libp2p.ShellSockaddr.RISCV64.expand inst

def executeScalar : instruction → SailM ExecutionResult
  | .JAL (imm, rd) => execute_JAL imm rd
  | i => Libp2p.ShellSockaddr.RISCV64.executeScalar i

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
def executableExtent : Nat := 132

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
    | .LOAD (offset, src, _, _, width) =>
      (if (match src with | .Regidx n => n) = 11#5 then s.regs.get? .x11 else s.regs.get? .x10).map fun p => (p + sign_extend (m := 64) offset, width)
    | .STORE (offset, _, src, width) =>
      (if (match src with | .Regidx number => number) = 12#5 then s.regs.get? .x12 else s.regs.get? .x11).map fun p => (p + sign_extend (m := 64) offset, width)
    | _ => none⟩

def siteAt (index : Fin 40) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 40) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 40) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 40) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 40) (s : Machine)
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

end Libp2p.ShellAddress.RISCV64
