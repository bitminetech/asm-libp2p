import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfc010113, .ITYPE (4032, r 2, r 2, .ADDI), .ITYPE (4032, r 2, r 2, .ADDI)⟩,
   ⟨4, .base 0x02113c23, .STORE (56, r 1, r 2, 8), .STORE (56, r 1, r 2, 8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16, r 10, r 2, 8), .STORE (16, r 10, r 2, 8)⟩,
   ⟨12, .base 0x02053023, .STORE (32, r 0, r 10, 8), .STORE (32, r 0, r 10, 8)⟩,
   ⟨16, .base 0x06053023, .STORE (96, r 0, r 10, 8), .STORE (96, r 0, r 10, 8)⟩,
   ⟨20, .base 0x02850813, .ITYPE (40, r 10, r 16, .ADDI), .ITYPE (40, r 10, r 16, .ADDI)⟩,
   ⟨24, .base 0x01800893, .ITYPE (24, r 0, r 17, .ADDI), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨28, .base 0x00000713, .ITYPE (0, r 0, r 14, .ADDI), .ITYPE (0, r 0, r 14, .ADDI)⟩,
   ⟨32, .base 0x00083503, .LOAD (0, r 16, r 10, false, 8), .LOAD (0, r 16, r 10, false, 8)⟩,
   ⟨36, .base 0xfff00793, .ITYPE (4095, r 0, r 15, .ADDI), .ITYPE (4095, r 0, r 15, .ADDI)⟩,
   ⟨40, .base 0x00f83023, .STORE (0, r 15, r 16, 8), .STORE (0, r 15, r 16, 8)⟩,
   ⟨44, .base 0x00071c63, .BTYPE (24, r 0, r 14, .BNE), .BTYPE (24, r 0, r 14, .BNE)⟩,
   ⟨48, .base 0x00880813, .ITYPE (8, r 16, r 16, .ADDI), .ITYPE (8, r 16, r 16, .ADDI)⟩,
   ⟨52, .base 0xfeb88793, .ITYPE (4075, r 17, r 15, .ADDI), .ITYPE (4075, r 17, r 15, .ADDI)⟩,
   ⟨56, .base 0x00079a63, .BTYPE (20, r 0, r 15, .BNE), .BTYPE (20, r 0, r 15, .BNE)⟩,
   ⟨60, .base 0x02080813, .ITYPE (32, r 16, r 16, .ADDI), .ITYPE (32, r 16, r 16, .ADDI)⟩,
   ⟨64, .base 0x00c0006f, .JAL (12, r 0), .JAL (12, r 0)⟩,
   ⟨68, .base 0x00083823, .STORE (16, r 0, r 16, 8), .STORE (16, r 0, r 16, 8)⟩,
   ⟨72, .base 0x00e80833, .RTYPE (r 14, r 16, r 16, .ADD), .RTYPE (r 14, r 16, r 16, .ADD)⟩,
   ⟨76, .base 0x00150793, .ITYPE (1, r 10, r 15, .ADDI), .ITYPE (1, r 10, r 15, .ADDI)⟩,
   ⟨80, .base 0x02078263, .BTYPE (36, r 0, r 15, .BEQ), .BTYPE (36, r 0, r 15, .BEQ)⟩,
   ⟨84, .base 0x01013c23, .STORE (24, r 16, r 2, 8), .STORE (24, r 16, r 2, 8)⟩,
   ⟨88, .base 0x03113023, .STORE (32, r 17, r 2, 8), .STORE (32, r 17, r 2, 8)⟩,
   ⟨92, .base 0x02e13423, .STORE (40, r 14, r 2, 8), .STORE (40, r 14, r 2, 8)⟩,
   ⟨96, .base 0x03900893, .ITYPE (57, r 0, r 17, .ADDI), .ITYPE (57, r 0, r 17, .ADDI)⟩,
   ⟨100, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨104, .base 0x01813803, .LOAD (24, r 2, r 16, false, 8), .LOAD (24, r 2, r 16, false, 8)⟩,
   ⟨108, .base 0x02013883, .LOAD (32, r 2, r 17, false, 8), .LOAD (32, r 2, r 17, false, 8)⟩,
   ⟨112, .base 0x02813703, .LOAD (40, r 2, r 14, false, 8), .LOAD (40, r 2, r 14, false, 8)⟩,
   ⟨116, .base 0xfff88893, .ITYPE (4095, r 17, r 17, .ADDI), .ITYPE (4095, r 17, r 17, .ADDI)⟩,
   ⟨120, .base 0xfa0894e3, .BTYPE (8104, r 0, r 17, .BNE), .BTYPE (8104, r 0, r 17, .BNE)⟩,
   ⟨124, .base 0x01013503, .LOAD (16, r 2, r 10, false, 8), .LOAD (16, r 2, r 10, false, 8)⟩,
   ⟨128, .base 0x00071c63, .BTYPE (24, r 0, r 14, .BNE), .BTYPE (24, r 0, r 14, .BNE)⟩,
   ⟨132, .base 0x05853803, .LOAD (88, r 10, r 16, false, 8), .LOAD (88, r 10, r 16, false, 8)⟩,
   ⟨136, .base 0x01050833, .RTYPE (r 16, r 10, r 16, .ADD), .RTYPE (r 16, r 10, r 16, .ADD)⟩,
   ⟨140, .base 0x00853883, .LOAD (8, r 10, r 17, false, 8), .LOAD (8, r 10, r 17, false, 8)⟩,
   ⟨144, .base 0x01853703, .LOAD (24, r 10, r 14, false, 8), .LOAD (24, r 10, r 14, false, 8)⟩,
   ⟨148, .base 0xf8dff06f, .JAL (2097036, r 0), .JAL (2097036, r 0)⟩,
   ⟨152, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨156, .base 0x03813083, .LOAD (56, r 2, r 1, false, 8), .LOAD (56, r 2, r 1, false, 8)⟩,
   ⟨160, .base 0x04010113, .ITYPE (64, r 2, r 2, .ADDI), .ITYPE (64, r 2, r 2, .ADDI)⟩,
   ⟨164, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def executeScalar : instruction → SailM ExecutionResult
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

def executableExtent : Nat := 168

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
  | .Regidx 2 => s.regs.get? .x2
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

def siteAt (index : Fin 42) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 42) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 42) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 42) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 42) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellClose.RISCV64
