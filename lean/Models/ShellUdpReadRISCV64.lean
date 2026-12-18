import Models.GsReadyRISCV64

noncomputable section

namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf3010113, .ITYPE (3888, r 2, r 2, .ADDI), .ITYPE (3888, r 2, r 2, .ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0, r 1, r 2, 8), .STORE (0, r 1, r 2, 8)⟩,
   ⟨8, .base 0x00913423, .STORE (8, r 9, r 2, 8), .STORE (8, r 9, r 2, 8)⟩,
   ⟨12, .base 0x01213823, .STORE (16, r 18, r 2, 8), .STORE (16, r 18, r 2, 8)⟩,
   ⟨16, .base 0x01313c23, .STORE (24, r 19, r 2, 8), .STORE (24, r 19, r 2, 8)⟩,
   ⟨20, .base 0x03413023, .STORE (32, r 20, r 2, 8), .STORE (32, r 20, r 2, 8)⟩,
   ⟨24, .base 0x03513423, .STORE (40, r 21, r 2, 8), .STORE (40, r 21, r 2, 8)⟩,
   ⟨28, .base 0x03613823, .STORE (48, r 22, r 2, 8), .STORE (48, r 22, r 2, 8)⟩,
   ⟨32, .base 0x00050493, .ITYPE (0, r 10, r 9, .ADDI), .ITYPE (0, r 10, r 9, .ADDI)⟩,
   ⟨36, .base 0x00058913, .ITYPE (0, r 11, r 18, .ADDI), .ITYPE (0, r 11, r 18, .ADDI)⟩,
   ⟨40, .base 0x00063983, .LOAD (0, r 12, r 19, false, 8), .LOAD (0, r 12, r 19, false, 8)⟩,
   ⟨44, .base 0x06848293, .ITYPE (104, r 9, r 5, .ADDI), .ITYPE (104, r 9, r 5, .ADDI)⟩,
   ⟨48, .base 0x00399313, .SHIFTIOP (3, r 19, r 6, .SLLI), .SHIFTIOP (3, r 19, r 6, .SLLI)⟩,
   ⟨52, .base 0x006282b3, .RTYPE (r 6, r 5, r 5, .ADD), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨56, .base 0x0002ba03, .LOAD (0, r 5, r 20, false, 8), .LOAD (0, r 5, r 20, false, 8)⟩,
   ⟨60, .base 0x00093283, .LOAD (0, r 18, r 5, false, 8), .LOAD (0, r 18, r 5, false, 8)⟩,
   ⟨64, .base 0x00893303, .LOAD (8, r 18, r 6, false, 8), .LOAD (8, r 18, r 6, false, 8)⟩,
   ⟨68, .base 0x01093383, .LOAD (16, r 18, r 7, false, 8), .LOAD (16, r 18, r 7, false, 8)⟩,
   ⟨72, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB), .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨76, .base 0x407282b3, .RTYPE (r 7, r 5, r 5, .SUB), .RTYPE (r 7, r 5, r 5, .SUB)⟩,
   ⟨80, .base 0x00001e37, .UTYPE (1, r 28, .LUI), .UTYPE (1, r 28, .LUI)⟩,
   ⟨84, .base 0x840e0e13, .ITYPE (2112, r 28, r 28, .ADDI), .ITYPE (2112, r 28, r 28, .ADDI)⟩,
   ⟨88, .base 0x09c2e463, .BTYPE (136, r 28, r 5, .BLTU), .BTYPE (136, r 28, r 5, .BLTU)⟩,
   ⟨92, .base 0x00690ab3, .RTYPE (r 6, r 18, r 21, .ADD), .RTYPE (r 6, r 18, r 21, .ADD)⟩,
   ⟨96, .base 0x007a8ab3, .RTYPE (r 7, r 21, r 21, .ADD), .RTYPE (r 7, r 21, r 21, .ADD)⟩,
   ⟨100, .base 0x08000293, .ITYPE (128, r 0, r 5, .ADDI), .ITYPE (128, r 0, r 5, .ADDI)⟩,
   ⟨104, .base 0x0c513023, .STORE (192, r 5, r 2, 8), .STORE (192, r 5, r 2, 8)⟩,
   ⟨108, .base 0x000a0513, .ITYPE (0, r 20, r 10, .ADDI), .ITYPE (0, r 20, r 10, .ADDI)⟩,
   ⟨112, .base 0x040a8593, .ITYPE (64, r 21, r 11, .ADDI), .ITYPE (64, r 21, r 11, .ADDI)⟩,
   ⟨116, .base 0x00100613, .ITYPE (1, r 0, r 12, .ADDI), .ITYPE (1, r 0, r 12, .ADDI)⟩,
   ⟨120, .base 0x00b61613, .SHIFTIOP (11, r 12, r 12, .SLLI), .SHIFTIOP (11, r 12, r 12, .SLLI)⟩,
   ⟨124, .base 0x04010713, .ITYPE (64, r 2, r 14, .ADDI), .ITYPE (64, r 2, r 14, .ADDI)⟩,
   ⟨128, .base 0x0c010793, .ITYPE (192, r 2, r 15, .ADDI), .ITYPE (192, r 2, r 15, .ADDI)⟩,
   ⟨132, .base 0x04000693, .ITYPE (64, r 0, r 13, .ADDI), .ITYPE (64, r 0, r 13, .ADDI)⟩,
   ⟨136, .base 0x0cf00893, .ITYPE (207, r 0, r 17, .ADDI), .ITYPE (207, r 0, r 17, .ADDI)⟩,
   ⟨140, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨144, .base 0x00100293, .ITYPE (1, r 0, r 5, .ADDI), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨148, .base 0x00b29293, .SHIFTIOP (11, r 5, r 5, .SLLI), .SHIFTIOP (11, r 5, r 5, .SLLI)⟩,
   ⟨152, .base 0x04a2e463, .BTYPE (72, r 10, r 5, .BLTU), .BTYPE (72, r 10, r 5, .BLTU)⟩,
   ⟨156, .base 0x00050b13, .ITYPE (0, r 10, r 22, .ADDI), .ITYPE (0, r 10, r 22, .ADDI)⟩,
   ⟨160, .base 0x04010513, .ITYPE (64, r 2, r 10, .ADDI), .ITYPE (64, r 2, r 10, .ADDI)⟩,
   ⟨164, .base 0x0c010593, .ITYPE (192, r 2, r 11, .ADDI), .ITYPE (192, r 2, r 11, .ADDI)⟩,
   ⟨168, .base 0x018a8613, .ITYPE (24, r 21, r 12, .ADDI), .ITYPE (24, r 21, r 12, .ADDI)⟩,
   ⟨172, .base 0xf74ff0ef, .JAL (2094964, r 1), .JAL (2094964, r 1)⟩,
   ⟨176, .base 0x02051863, .BTYPE (48, r 0, r 10, .BNE), .BTYPE (48, r 0, r 10, .BNE)⟩,
   ⟨180, .base 0x047b0313, .ITYPE (71, r 22, r 6, .ADDI), .ITYPE (71, r 22, r 6, .ADDI)⟩,
   ⟨184, .base 0xff837313, .ITYPE (4088, r 6, r 6, .ANDI), .ITYPE (4088, r 6, r 6, .ANDI)⟩,
   ⟨188, .base 0x006ab023, .STORE (0, r 6, r 21, 8), .STORE (0, r 6, r 21, 8)⟩,
   ⟨192, .base 0x01800393, .ITYPE (24, r 0, r 7, .ADDI), .ITYPE (24, r 0, r 7, .ADDI)⟩,
   ⟨196, .base 0x007ab423, .STORE (8, r 7, r 21, 8), .STORE (8, r 7, r 21, 8)⟩,
   ⟨200, .base 0x013ab823, .STORE (16, r 19, r 21, 8), .STORE (16, r 19, r 21, 8)⟩,
   ⟨204, .base 0x036abc23, .STORE (56, r 22, r 21, 8), .STORE (56, r 22, r 21, 8)⟩,
   ⟨208, .base 0x01093383, .LOAD (16, r 18, r 7, false, 8), .LOAD (16, r 18, r 7, false, 8)⟩,
   ⟨212, .base 0x006383b3, .RTYPE (r 6, r 7, r 7, .ADD), .RTYPE (r 6, r 7, r 7, .ADD)⟩,
   ⟨216, .base 0x00793823, .STORE (16, r 7, r 18, 8), .STORE (16, r 7, r 18, 8)⟩,
   ⟨220, .base 0xf61ff06f, .JAL (2096992, r 0), .JAL (2096992, r 0)⟩,
   ⟨224, .base 0x00000513, .ITYPE (0, r 0, r 10, .ADDI), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨228, .base 0x00013083, .LOAD (0, r 2, r 1, false, 8), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨232, .base 0x00813483, .LOAD (8, r 2, r 9, false, 8), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨236, .base 0x01013903, .LOAD (16, r 2, r 18, false, 8), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨240, .base 0x01813983, .LOAD (24, r 2, r 19, false, 8), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨244, .base 0x02013a03, .LOAD (32, r 2, r 20, false, 8), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨248, .base 0x02813a83, .LOAD (40, r 2, r 21, false, 8), .LOAD (40, r 2, r 21, false, 8)⟩,
   ⟨252, .base 0x03013b03, .LOAD (48, r 2, r 22, false, 8), .LOAD (48, r 2, r 22, false, 8)⟩,
   ⟨256, .base 0x0d010113, .ITYPE (208, r 2, r 2, .ADDI), .ITYPE (208, r 2, r 2, .ADDI)⟩,
   ⟨260, .base 0x00008067, .JALR (0, r 1, r 0), .JALR (0, r 1, r 0)⟩]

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

def executableExtent : Nat := 264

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
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 18 => s.regs.get? .x18
  | .Regidx 21 => s.regs.get? .x21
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

def siteAt (index : Fin 66) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 66) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 66) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 66) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 66) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ShellUdpRead.RISCV64
