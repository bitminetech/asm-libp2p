import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xfc010113, .ITYPE (4032, r 2, r 2, .ADDI), .ITYPE (4032, r 2, r 2, .ADDI)⟩,
   ⟨4, .base 0x02113c23, .STORE (56, r 1, r 2, 8), .STORE (56, r 1, r 2, 8)⟩,
   ⟨8, .base 0x02b13823, .STORE (48, r 11, r 2, 8), .STORE (48, r 11, r 2, 8)⟩,
   ⟨12, .base 0x00010593, .ITYPE (0, r 2, r 11, .ADDI), .ITYPE (0, r 2, r 11, .ADDI)⟩,
   ⟨16, .base 0xf51ff0ef, .JAL (2096976, r 1), .JAL (2096976, r 1)⟩,
   ⟨20, .base 0x08051463, .BTYPE (136, r 0, r 10, .BNE), .BTYPE (136, r 0, r 10, .BNE)⟩,
   ⟨24, .base 0x00100513, .ITYPE (1, r 0, r 10, .ADDI), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨28, .base 0x03013583, .LOAD (48, r 2, r 11, false, 8), .LOAD (48, r 2, r 11, false, 8)⟩,
   ⟨32, .base 0x0005b603, .LOAD (0, r 11, r 12, false, 8), .LOAD (0, r 11, r 12, false, 8)⟩,
   ⟨36, .base 0x00013683, .LOAD (0, r 2, r 13, false, 8), .LOAD (0, r 2, r 13, false, 8)⟩,
   ⟨40, .base 0x06d66a63, .BTYPE (116, r 13, r 12, .BLTU), .BTYPE (116, r 13, r 12, .BLTU)⟩,
   ⟨44, .base 0xfff00793, .ITYPE (4095, r 0, r 15, .ADDI), .ITYPE (4095, r 0, r 15, .ADDI)⟩,
   ⟨48, .base 0x02858813, .ITYPE (40, r 11, r 16, .ADDI), .ITYPE (40, r 11, r 16, .ADDI)⟩,
   ⟨52, .base 0x01c00893, .ITYPE (28, r 0, r 17, .ADDI), .ITYPE (28, r 0, r 17, .ADDI)⟩,
   ⟨56, .base 0x00f83023, .STORE (0, r 15, r 16, 8), .STORE (0, r 15, r 16, 8)⟩,
   ⟨60, .base 0x00880813, .ITYPE (8, r 16, r 16, .ADDI), .ITYPE (8, r 16, r 16, .ADDI)⟩,
   ⟨64, .base 0xfff88893, .ITYPE (4095, r 17, r 17, .ADDI), .ITYPE (4095, r 17, r 17, .ADDI)⟩,
   ⟨68, .base 0xfe089ae3, .BTYPE (8180, r 0, r 17, .BNE), .BTYPE (8180, r 0, r 17, .BNE)⟩,
   ⟨72, .base 0x00813883, .LOAD (8, r 2, r 17, false, 8), .LOAD (8, r 2, r 17, false, 8)⟩,
   ⟨76, .base 0x01013603, .LOAD (16, r 2, r 12, false, 8), .LOAD (16, r 2, r 12, false, 8)⟩,
   ⟨80, .base 0x01813703, .LOAD (24, r 2, r 14, false, 8), .LOAD (24, r 2, r 14, false, 8)⟩,
   ⟨84, .base 0x02013683, .LOAD (32, r 2, r 13, false, 8), .LOAD (32, r 2, r 13, false, 8)⟩,
   ⟨88, .base 0x02813803, .LOAD (40, r 2, r 16, false, 8), .LOAD (40, r 2, r 16, false, 8)⟩,
   ⟨92, .base 0x0115b423, .STORE (8, r 17, r 11, 8), .STORE (8, r 17, r 11, 8)⟩,
   ⟨96, .base 0x00c5b823, .STORE (16, r 12, r 11, 8), .STORE (16, r 12, r 11, 8)⟩,
   ⟨100, .base 0x00e5bc23, .STORE (24, r 14, r 11, 8), .STORE (24, r 14, r 11, 8)⟩,
   ⟨104, .base 0x0205b023, .STORE (32, r 0, r 11, 8), .STORE (32, r 0, r 11, 8)⟩,
   ⟨108, .base 0x04d5b823, .STORE (80, r 13, r 11, 8), .STORE (80, r 13, r 11, 8)⟩,
   ⟨112, .base 0x0505bc23, .STORE (88, r 16, r 11, 8), .STORE (88, r 16, r 11, 8)⟩,
   ⟨116, .base 0x0605b023, .STORE (96, r 0, r 11, 8), .STORE (96, r 0, r 11, 8)⟩,
   ⟨120, .base 0x01058833, .RTYPE (r 16, r 11, r 16, .ADD), .RTYPE (r 16, r 11, r 16, .ADD)⟩,
   ⟨124, .base 0x00f83023, .STORE (0, r 15, r 16, 8), .STORE (0, r 15, r 16, 8)⟩,
   ⟨128, .base 0x00083823, .STORE (16, r 0, r 16, 8), .STORE (16, r 0, r 16, 8)⟩,
   ⟨132, .base 0x00083c23, .STORE (24, r 0, r 16, 8), .STORE (24, r 0, r 16, 8)⟩,
   ⟨136, .base 0x00e80833, .RTYPE (r 14, r 16, r 16, .ADD), .RTYPE (r 14, r 16, r 16, .ADD)⟩,
   ⟨140, .base 0xfff88893, .ITYPE (4095, r 17, r 17, .ADDI), .ITYPE (4095, r 17, r 17, .ADDI)⟩,
   ⟨144, .base 0xfe0896e3, .BTYPE (8172, r 0, r 17, .BNE), .BTYPE (8172, r 0, r 17, .BNE)⟩,
   ⟨148, .base 0x0405b423, .STORE (72, r 0, r 11, 8), .STORE (72, r 0, r 11, 8)⟩,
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

end Libp2p.ShellInit.RISCV64
