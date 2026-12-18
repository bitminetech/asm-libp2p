import Requirements.QResetRISCV64Equal
import Requirements.StreamRISCV64Equal
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.QOpened

noncomputable section

namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf8010113, .ITYPE (3968,r 2,r 2,.ADDI), .ITYPE (3968,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00050693, .ITYPE (0,r 10,r 13,.ADDI), .ITYPE (0,r 10,r 13,.ADDI)⟩,
   ⟨12, .base 0x00058513, .ITYPE (0,r 11,r 10,.ADDI), .ITYPE (0,r 11,r 10,.ADDI)⟩,
   ⟨16, .base 0x00068593, .ITYPE (0,r 13,r 11,.ADDI), .ITYPE (0,r 13,r 11,.ADDI)⟩,
   ⟨20, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨24, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨28, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨32, .base 0x0105b703, .LOAD (16,r 11,r 14,false,8), .LOAD (16,r 11,r 14,false,8)⟩,
   ⟨36, .base 0x02e13423, .STORE (40,r 14,r 2,8), .STORE (40,r 14,r 2,8)⟩,
   ⟨40, .base 0x0205b683, .LOAD (32,r 11,r 13,false,8), .LOAD (32,r 11,r 13,false,8)⟩,
   ⟨44, .base 0x08068063, .BTYPE (128,r 0,r 13,.BEQ), .BTYPE (128,r 0,r 13,.BEQ)⟩,
   ⟨48, .base 0x02d13c23, .STORE (56,r 13,r 2,8), .STORE (56,r 13,r 2,8)⟩,
   ⟨52, .base 0x03810593, .ITYPE (56,r 2,r 11,.ADDI), .ITYPE (56,r 2,r 11,.ADDI)⟩,
   ⟨56, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨60, .base 0xec4f10ef, .JAL (2037444,r 1), .JAL (2037444,r 1)⟩,
   ⟨64, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨68, .base 0x0c070063, .BTYPE (192,r 0,r 14,.BEQ), .BTYPE (192,r 0,r 14,.BEQ)⟩,
   ⟨72, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨76, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨80, .base 0x01073683, .LOAD (16,r 14,r 13,false,8), .LOAD (16,r 14,r 13,false,8)⟩,
   ⟨84, .base 0x0a069863, .BTYPE (176,r 0,r 13,.BNE), .BTYPE (176,r 0,r 13,.BNE)⟩,
   ⟨88, .base 0x00873783, .LOAD (8,r 14,r 15,false,8), .LOAD (8,r 14,r 15,false,8)⟩,
   ⟨92, .base 0x69000813, .ITYPE (1680,r 0,r 16,.ADDI), .ITYPE (1680,r 0,r 16,.ADDI)⟩,
   ⟨96, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨100, .base 0x51053703, .LOAD (1296,r 10,r 14,false,8), .LOAD (1296,r 10,r 14,false,8)⟩,
   ⟨104, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨108, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨112, .base 0x00873783, .LOAD (8,r 14,r 15,false,8), .LOAD (8,r 14,r 15,false,8)⟩,
   ⟨116, .base 0x4007f793, .ITYPE (1024,r 15,r 15,.ANDI), .ITYPE (1024,r 15,r 15,.ANDI)⟩,
   ⟨120, .base 0x08078663, .BTYPE (140,r 0,r 15,.BEQ), .BTYPE (140,r 0,r 15,.BEQ)⟩,
   ⟨124, .base 0x68073783, .LOAD (1664,r 14,r 15,false,8), .LOAD (1664,r 14,r 15,false,8)⟩,
   ⟨128, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨132, .base 0x0185b803, .LOAD (24,r 11,r 16,false,8), .LOAD (24,r 11,r 16,false,8)⟩,
   ⟨136, .base 0x07079e63, .BTYPE (124,r 16,r 15,.BNE), .BTYPE (124,r 16,r 15,.BNE)⟩,
   ⟨140, .base 0x02813703, .LOAD (40,r 2,r 14,false,8), .LOAD (40,r 2,r 14,false,8)⟩,
   ⟨144, .base 0x08071a63, .BTYPE (148,r 0,r 14,.BNE), .BTYPE (148,r 0,r 14,.BNE)⟩,
   ⟨148, .base 0x00400693, .ITYPE (4,r 0,r 13,.ADDI), .ITYPE (4,r 0,r 13,.ADDI)⟩,
   ⟨152, .base 0x04d13023, .STORE (64,r 13,r 2,8), .STORE (64,r 13,r 2,8)⟩,
   ⟨156, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨160, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨164, .base 0xdfcf70ef, .JAL (2061820,r 1), .JAL (2061820,r 1)⟩,
   ⟨168, .base 0x0880006f, .JAL (136,r 0), .JAL (136,r 0)⟩,
   ⟨172, .base 0x01858593, .ITYPE (24,r 11,r 11,.ADDI), .ITYPE (24,r 11,r 11,.ADDI)⟩,
   ⟨176, .base 0x04810613, .ITYPE (72,r 2,r 12,.ADDI), .ITYPE (72,r 2,r 12,.ADDI)⟩,
   ⟨180, .base 0x9bdff0ef, .JAL (2095548,r 1), .JAL (2095548,r 1)⟩,
   ⟨184, .base 0x04813703, .LOAD (72,r 2,r 14,false,8), .LOAD (72,r 2,r 14,false,8)⟩,
   ⟨188, .base 0x04070463, .BTYPE (72,r 0,r 14,.BEQ), .BTYPE (72,r 0,r 14,.BEQ)⟩,
   ⟨192, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨196, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨200, .base 0x00073783, .LOAD (0,r 14,r 15,false,8), .LOAD (0,r 14,r 15,false,8)⟩,
   ⟨204, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨208, .base 0x00600813, .ITYPE (6,r 0,r 16,.ADDI), .ITYPE (6,r 0,r 16,.ADDI)⟩,
   ⟨212, .base 0x03079863, .BTYPE (48,r 16,r 15,.BNE), .BTYPE (48,r 16,r 15,.BNE)⟩,
   ⟨216, .base 0x02813703, .LOAD (40,r 2,r 14,false,8), .LOAD (40,r 2,r 14,false,8)⟩,
   ⟨220, .base 0x04070a63, .BTYPE (84,r 0,r 14,.BEQ), .BTYPE (84,r 0,r 14,.BEQ)⟩,
   ⟨224, .base 0x04e13823, .STORE (80,r 14,r 2,8), .STORE (80,r 14,r 2,8)⟩,
   ⟨228, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨232, .base 0x04d13c23, .STORE (88,r 13,r 2,8), .STORE (88,r 13,r 2,8)⟩,
   ⟨236, .base 0x04810593, .ITYPE (72,r 2,r 11,.ADDI), .ITYPE (72,r 2,r 11,.ADDI)⟩,
   ⟨240, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨244, .base 0xe9df70ef, .JAL (2064028,r 1), .JAL (2064028,r 1)⟩,
   ⟨248, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨252, .base 0x00070463, .BTYPE (8,r 0,r 14,.BEQ), .BTYPE (8,r 0,r 14,.BEQ)⟩,
   ⟨256, .base 0x0240006f, .JAL (36,r 0), .JAL (36,r 0)⟩,
   ⟨260, .base 0x02813703, .LOAD (40,r 2,r 14,false,8), .LOAD (40,r 2,r 14,false,8)⟩,
   ⟨264, .base 0x02070463, .BTYPE (40,r 0,r 14,.BEQ), .BTYPE (40,r 0,r 14,.BEQ)⟩,
   ⟨268, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨272, .base 0x5e053703, .LOAD (1504,r 10,r 14,false,8), .LOAD (1504,r 10,r 14,false,8)⟩,
   ⟨276, .base 0x00e50533, .RTYPE (r 14,r 10,r 10,.ADD), .RTYPE (r 14,r 10,r 10,.ADD)⟩,
   ⟨280, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨284, .base 0x885ff0ef, .JAL (2095236,r 1), .JAL (2095236,r 1)⟩,
   ⟨288, .base 0x0100006f, .JAL (16,r 0), .JAL (16,r 0)⟩,
   ⟨292, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨296, .base 0x02810593, .ITYPE (40,r 2,r 11,.ADDI), .ITYPE (40,r 2,r 11,.ADDI)⟩,
   ⟨300, .base 0xa35ff0ef, .JAL (2095668,r 1), .JAL (2095668,r 1)⟩,
   ⟨304, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨308, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨312, .base 0x08010113, .ITYPE (128,r 2,r 2,.ADDI), .ITYPE (128,r 2,r 2,.ADDI)⟩,
   ⟨316, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | i => Libp2p.ShellAddress.RISCV64.executeScalar i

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

def executableExtent : Nat := 320

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 14 => s.regs.get? .x14
  | .Regidx 15 => s.regs.get? .x15
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 17 => s.regs.get? .x17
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

def siteAt (index : Fin 80) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 80) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 80) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 80) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 80) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

@[reducible] def streamPlacement : Stream.RISCV64.Placement := ⟨-128, by decide +kernel⟩

@[reducible] def qResetPlacement : QReset.RISCV64.Placement := ⟨-128, by decide +kernel⟩

end Libp2p.QOpened.RISCV64
