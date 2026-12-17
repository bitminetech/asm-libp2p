import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00050813, .ITYPE (0, r 10, r 16, .ADDI), .ITYPE (0, r 10, r 16, .ADDI)⟩,
   ⟨4, .base 0x00100513, .ITYPE (1, r 0, r 10, .ADDI), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨8, .base 0x00880593, .ITYPE (8, r 16, r 11, .ADDI), .ITYPE (8, r 16, r 11, .ADDI)⟩,
   ⟨12, .base 0x07100893, .ITYPE (113, r 0, r 17, .ADDI), .ITYPE (113, r 0, r 17, .ADDI)⟩,
   ⟨16, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨20, .base 0x06051663, .BTYPE (108, r 0, r 10, .BNE), .BTYPE (108, r 0, r 10, .BNE)⟩,
   ⟨24, .base 0x00883683, .LOAD (8, r 16, r 13, false, 8), .LOAD (8, r 16, r 13, false, 8)⟩,
   ⟨28, .base 0x01083703, .LOAD (16, r 16, r 14, false, 8), .LOAD (16, r 16, r 14, false, 8)⟩,
   ⟨32, .base 0x3e800793, .ITYPE (1000, r 0, r 15, .ADDI), .ITYPE (1000, r 0, r 15, .ADDI)⟩,
   ⟨36, .base 0x02f686b3, .MUL (r 15, r 13, r 13, ⟨.Low,.Signed,.Signed⟩), .MUL (r 15, r 13, r 13, ⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨40, .base 0x02f686b3, .MUL (r 15, r 13, r 13, ⟨.Low,.Signed,.Signed⟩), .MUL (r 15, r 13, r 13, ⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨44, .base 0x02f75733, .DIV (r 15, r 14, r 14, true), .DIV (r 15, r 14, r 14, true)⟩,
   ⟨48, .base 0x00e686b3, .RTYPE (r 14, r 13, r 13, .ADD), .RTYPE (r 14, r 13, r 13, .ADD)⟩,
   ⟨52, .base 0x02d83423, .STORE (40, r 13, r 16, 8), .STORE (40, r 13, r 16, 8)⟩,
   ⟨56, .base 0x02f6d6b3, .DIV (r 15, r 13, r 13, true), .DIV (r 15, r 13, r 13, true)⟩,
   ⟨60, .base 0x00d83023, .STORE (0, r 13, r 16, 8), .STORE (0, r 13, r 16, 8)⟩,
   ⟨64, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨68, .base 0x00880593, .ITYPE (8, r 16, r 11, .ADDI), .ITYPE (8, r 16, r 11, .ADDI)⟩,
   ⟨72, .base 0x07100893, .ITYPE (113, r 0, r 17, .ADDI), .ITYPE (113, r 0, r 17, .ADDI)⟩,
   ⟨76, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨80, .base 0x02051863, .BTYPE (48, r 0, r 10, .BNE), .BTYPE (48, r 0, r 10, .BNE)⟩,
   ⟨84, .base 0x00883683, .LOAD (8, r 16, r 13, false, 8), .LOAD (8, r 16, r 13, false, 8)⟩,
   ⟨88, .base 0x02d83823, .STORE (48, r 13, r 16, 8), .STORE (48, r 13, r 16, 8)⟩,
   ⟨92, .base 0x00880513, .ITYPE (8, r 16, r 10, .ADDI), .ITYPE (8, r 16, r 10, .ADDI)⟩,
   ⟨96, .base 0x02000593, .ITYPE (32, r 0, r 11, .ADDI), .ITYPE (32, r 0, r 11, .ADDI)⟩,
   ⟨100, .base 0x00000613, .ITYPE (0, r 0, r 12, .ADDI), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨104, .base 0x11600893, .ITYPE (278, r 0, r 17, .ADDI), .ITYPE (278, r 0, r 17, .ADDI)⟩,
   ⟨108, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨112, .base 0x02000593, .ITYPE (32, r 0, r 11, .ADDI), .ITYPE (32, r 0, r 11, .ADDI)⟩,
   ⟨116, .base 0x00b51663, .BTYPE (12, r 11, r 10, .BNE), .BTYPE (12, r 11, r 10, .BNE)⟩,
   ⟨120, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨124, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩,
   ⟨128, .base 0x00800513, .ITYPE (8, r 0, r 10, .ADDI), .ITYPE (8, r 0, r 10, .ADDI)⟩,
   ⟨132, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def executeScalar : instruction → SailM ExecutionResult
  | .MUL (y,x,d,op) => execute_MUL y x d op
  | .DIV (y,x,d,u) => execute_DIV y x d u
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

def executeLeaf := executeScalar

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

def executableExtent : Nat := 136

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

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 14 => s.regs.get? .x14
  | _ => none

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD (offset, src, _, _, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | .STORE (offset, _, src, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | _ => none⟩

def siteAt (index : Fin 34) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 34) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 34) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 34) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 34) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellClock.RISCV64
