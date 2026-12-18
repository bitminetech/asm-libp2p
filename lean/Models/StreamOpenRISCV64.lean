import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.StreamOpen

noncomputable section

namespace Libp2p.StreamOpen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf3010113, .ITYPE (3888,r 2,r 2,.ADDI), .ITYPE (3888,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨20, .base 0x0005b683, .LOAD (0,r 11,r 13,false,8), .LOAD (0,r 11,r 13,false,8)⟩,
   ⟨24, .base 0x02d13823, .STORE (48,r 13,r 2,8), .STORE (48,r 13,r 2,8)⟩,
   ⟨28, .base 0x00a686b3, .RTYPE (r 10,r 13,r 13,.ADD), .RTYPE (r 10,r 13,r 13,.ADD)⟩,
   ⟨32, .base 0x0086b703, .LOAD (8,r 13,r 14,false,8), .LOAD (8,r 13,r 14,false,8)⟩,
   ⟨36, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨40, .base 0x40077813, .ITYPE (1024,r 14,r 16,.ANDI), .ITYPE (1024,r 14,r 16,.ANDI)⟩,
   ⟨44, .base 0x02081063, .BTYPE (32,r 0,r 16,.BNE), .BTYPE (32,r 0,r 16,.BNE)⟩,
   ⟨48, .base 0x5d06b783, .LOAD (1488,r 13,r 15,false,8), .LOAD (1488,r 13,r 15,false,8)⟩,
   ⟨52, .base 0x00100813, .ITYPE (1,r 0,r 16,.ADDI), .ITYPE (1,r 0,r 16,.ADDI)⟩,
   ⟨56, .base 0x00277893, .ITYPE (2,r 14,r 17,.ANDI), .ITYPE (2,r 14,r 17,.ANDI)⟩,
   ⟨60, .base 0x00088463, .BTYPE (8,r 0,r 17,.BEQ), .BTYPE (8,r 0,r 17,.BEQ)⟩,
   ⟨64, .base 0x00200813, .ITYPE (2,r 0,r 16,.ADDI), .ITYPE (2,r 0,r 16,.ADDI)⟩,
   ⟨68, .base 0x00f80833, .RTYPE (r 15,r 16,r 16,.ADD), .RTYPE (r 15,r 16,r 16,.ADD)⟩,
   ⟨72, .base 0x5d06b823, .STORE (1488,r 16,r 13,8), .STORE (1488,r 16,r 13,8)⟩,
   ⟨76, .base 0x02f13c23, .STORE (56,r 15,r 2,8), .STORE (56,r 15,r 2,8)⟩,
   ⟨80, .base 0x00100713, .ITYPE (1,r 0,r 14,.ADDI), .ITYPE (1,r 0,r 14,.ADDI)⟩,
   ⟨84, .base 0x04e13023, .STORE (64,r 14,r 2,8), .STORE (64,r 14,r 2,8)⟩,
   ⟨88, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨92, .base 0x04810613, .ITYPE (72,r 2,r 12,.ADDI), .ITYPE (72,r 2,r 12,.ADDI)⟩,
   ⟨96, .base 0xb30f30ef, .JAL (2044720,r 1), .JAL (2044720,r 1)⟩,
   ⟨100, .base 0x04813683, .LOAD (72,r 2,r 13,false,8), .LOAD (72,r 2,r 13,false,8)⟩,
   ⟨104, .base 0x12068663, .BTYPE (300,r 0,r 13,.BEQ), .BTYPE (300,r 0,r 13,.BEQ)⟩,
   ⟨108, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨112, .base 0x01813703, .LOAD (24,r 2,r 14,false,8), .LOAD (24,r 2,r 14,false,8)⟩,
   ⟨116, .base 0x02d13823, .STORE (48,r 13,r 2,8), .STORE (48,r 13,r 2,8)⟩,
   ⟨120, .base 0x00a686b3, .RTYPE (r 10,r 13,r 13,.ADD), .RTYPE (r 10,r 13,r 13,.ADD)⟩,
   ⟨124, .base 0x00300793, .ITYPE (3,r 0,r 15,.ADDI), .ITYPE (3,r 0,r 15,.ADDI)⟩,
   ⟨128, .base 0x00f6bc23, .STORE (24,r 15,r 13,8), .STORE (24,r 15,r 13,8)⟩,
   ⟨132, .base 0x00873783, .LOAD (8,r 14,r 15,false,8), .LOAD (8,r 14,r 15,false,8)⟩,
   ⟨136, .base 0x16f6b023, .STORE (352,r 15,r 13,8), .STORE (352,r 15,r 13,8)⟩,
   ⟨140, .base 0x01073783, .LOAD (16,r 14,r 15,false,8), .LOAD (16,r 14,r 15,false,8)⟩,
   ⟨144, .base 0x02f6b823, .STORE (48,r 15,r 13,8), .STORE (48,r 15,r 13,8)⟩,
   ⟨148, .base 0x01873783, .LOAD (24,r 14,r 15,false,8), .LOAD (24,r 14,r 15,false,8)⟩,
   ⟨152, .base 0x12f6b023, .STORE (288,r 15,r 13,8), .STORE (288,r 15,r 13,8)⟩,
   ⟨156, .base 0x02073783, .LOAD (32,r 14,r 15,false,8), .LOAD (32,r 14,r 15,false,8)⟩,
   ⟨160, .base 0x12f6b423, .STORE (296,r 15,r 13,8), .STORE (296,r 15,r 13,8)⟩,
   ⟨164, .base 0x01300793, .ITYPE (19,r 0,r 15,.ADDI), .ITYPE (19,r 0,r 15,.ADDI)⟩,
   ⟨168, .base 0x02f13c23, .STORE (56,r 15,r 2,8), .STORE (56,r 15,r 2,8)⟩,
   ⟨172, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨176, .base 0xffff0617, .UTYPE (1048560,r 12,.AUIPC), .UTYPE (1048560,r 12,.AUIPC)⟩,
   ⟨180, .base 0x67860613, .ITYPE (1656,r 12,r 12,.ADDI), .ITYPE (1656,r 12,r 12,.ADDI)⟩,
   ⟨184, .base 0xda8f20ef, .JAL (2041256,r 1), .JAL (2041256,r 1)⟩,
   ⟨188, .base 0x00051e63, .BTYPE (28,r 0,r 10,.BNE), .BTYPE (28,r 0,r 10,.BNE)⟩,
   ⟨192, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨196, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨200, .base 0xc88f20ef, .JAL (2040968,r 1), .JAL (2040968,r 1)⟩,
   ⟨204, .base 0x00051663, .BTYPE (12,r 0,r 10,.BNE), .BTYPE (12,r 0,r 10,.BNE)⟩,
   ⟨208, .base 0x03013683, .LOAD (48,r 2,r 13,false,8), .LOAD (48,r 2,r 13,false,8)⟩,
   ⟨212, .base 0x0d40006f, .JAL (212,r 0), .JAL (212,r 0)⟩,
   ⟨216, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨220, .base 0x03013683, .LOAD (48,r 2,r 13,false,8), .LOAD (48,r 2,r 13,false,8)⟩,
   ⟨224, .base 0x00a686b3, .RTYPE (r 10,r 13,r 13,.ADD), .RTYPE (r 10,r 13,r 13,.ADD)⟩,
   ⟨228, .base 0x01813703, .LOAD (24,r 2,r 14,false,8), .LOAD (24,r 2,r 14,false,8)⟩,
   ⟨232, .base 0x00073703, .LOAD (0,r 14,r 14,false,8), .LOAD (0,r 14,r 14,false,8)⟩,
   ⟨236, .base 0x04e13823, .STORE (80,r 14,r 2,8), .STORE (80,r 14,r 2,8)⟩,
   ⟨240, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨244, .base 0x02f13c23, .STORE (56,r 15,r 2,8), .STORE (56,r 15,r 2,8)⟩,
   ⟨248, .base 0x06f13423, .STORE (104,r 15,r 2,8), .STORE (104,r 15,r 2,8)⟩,
   ⟨252, .base 0x1206b783, .LOAD (288,r 13,r 15,false,8), .LOAD (288,r 13,r 15,false,8)⟩,
   ⟨256, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨260, .base 0x5f070793, .ITYPE (1520,r 14,r 15,.ADDI), .ITYPE (1520,r 14,r 15,.ADDI)⟩,
   ⟨264, .base 0x04f13c23, .STORE (88,r 15,r 2,8), .STORE (88,r 15,r 2,8)⟩,
   ⟨268, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨272, .base 0x5f073783, .LOAD (1520,r 14,r 15,false,8), .LOAD (1520,r 14,r 15,false,8)⟩,
   ⟨276, .base 0x04f13423, .STORE (72,r 15,r 2,8), .STORE (72,r 15,r 2,8)⟩,
   ⟨280, .base 0x5f873783, .LOAD (1528,r 14,r 15,false,8), .LOAD (1528,r 14,r 15,false,8)⟩,
   ⟨284, .base 0x0af13023, .STORE (160,r 15,r 2,8), .STORE (160,r 15,r 2,8)⟩,
   ⟨288, .base 0x60873783, .LOAD (1544,r 14,r 15,false,8), .LOAD (1544,r 14,r 15,false,8)⟩,
   ⟨292, .base 0x0af13423, .STORE (168,r 15,r 2,8), .STORE (168,r 15,r 2,8)⟩,
   ⟨296, .base 0x5b873783, .LOAD (1464,r 14,r 15,false,8), .LOAD (1464,r 14,r 15,false,8)⟩,
   ⟨300, .base 0x0af13823, .STORE (176,r 15,r 2,8), .STORE (176,r 15,r 2,8)⟩,
   ⟨304, .base 0x0186b783, .LOAD (24,r 13,r 15,false,8), .LOAD (24,r 13,r 15,false,8)⟩,
   ⟨308, .base 0x06f13823, .STORE (112,r 15,r 2,8), .STORE (112,r 15,r 2,8)⟩,
   ⟨312, .base 0x0606b783, .LOAD (96,r 13,r 15,false,8), .LOAD (96,r 13,r 15,false,8)⟩,
   ⟨316, .base 0x06f13c23, .STORE (120,r 15,r 2,8), .STORE (120,r 15,r 2,8)⟩,
   ⟨320, .base 0x0686b783, .LOAD (104,r 13,r 15,false,8), .LOAD (104,r 13,r 15,false,8)⟩,
   ⟨324, .base 0x08f13023, .STORE (128,r 15,r 2,8), .STORE (128,r 15,r 2,8)⟩,
   ⟨328, .base 0x0006b783, .LOAD (0,r 13,r 15,false,8), .LOAD (0,r 13,r 15,false,8)⟩,
   ⟨332, .base 0x02079793, .SHIFTIOP (32,r 15,r 15,.SLLI), .SHIFTIOP (32,r 15,r 15,.SLLI)⟩,
   ⟨336, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨340, .base 0x08f13423, .STORE (136,r 15,r 2,8), .STORE (136,r 15,r 2,8)⟩,
   ⟨344, .base 0x0706b783, .LOAD (112,r 13,r 15,false,8), .LOAD (112,r 13,r 15,false,8)⟩,
   ⟨348, .base 0x08f13823, .STORE (144,r 15,r 2,8), .STORE (144,r 15,r 2,8)⟩,
   ⟨352, .base 0xfff00813, .ITYPE (4095,r 0,r 16,.ADDI), .ITYPE (4095,r 0,r 16,.ADDI)⟩,
   ⟨356, .base 0x09013c23, .STORE (152,r 16,r 2,8), .STORE (152,r 16,r 2,8)⟩,
   ⟨360, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨364, .base 0x01078c63, .BTYPE (24,r 16,r 15,.BEQ), .BTYPE (24,r 16,r 15,.BEQ)⟩,
   ⟨368, .base 0x52053883, .LOAD (1312,r 10,r 17,false,8), .LOAD (1312,r 10,r 17,false,8)⟩,
   ⟨372, .base 0x17000813, .ITYPE (368,r 0,r 16,.ADDI), .ITYPE (368,r 0,r 16,.ADDI)⟩,
   ⟨376, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨380, .base 0x00f888b3, .RTYPE (r 15,r 17,r 17,.ADD), .RTYPE (r 15,r 17,r 17,.ADD)⟩,
   ⟨384, .base 0x07888893, .ITYPE (120,r 17,r 17,.ADDI), .ITYPE (120,r 17,r 17,.ADDI)⟩,
   ⟨388, .base 0x07113023, .STORE (96,r 17,r 2,8), .STORE (96,r 17,r 2,8)⟩,
   ⟨392, .base 0x03010593, .ITYPE (48,r 2,r 11,.ADDI), .ITYPE (48,r 2,r 11,.ADDI)⟩,
   ⟨396, .base 0xb05ff0ef, .JAL (2095876,r 1), .JAL (2095876,r 1)⟩,
   ⟨400, .base 0x0140006f, .JAL (20,r 0), .JAL (20,r 0)⟩,
   ⟨404, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨408, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨412, .base 0x01858593, .ITYPE (24,r 11,r 11,.ADDI), .ITYPE (24,r 11,r 11,.ADDI)⟩,
   ⟨416, .base 0xd20ec0ef, .JAL (2016544,r 1), .JAL (2016544,r 1)⟩,
   ⟨420, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨424, .base 0x02013603, .LOAD (32,r 2,r 12,false,8), .LOAD (32,r 2,r 12,false,8)⟩,
   ⟨428, .base 0x00d63023, .STORE (0,r 13,r 12,8), .STORE (0,r 13,r 12,8)⟩,
   ⟨432, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨436, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨440, .base 0x0d010113, .ITYPE (208,r 2,r 2,.ADDI), .ITYPE (208,r 2,r 2,.ADDI)⟩,
   ⟨444, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 448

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

def siteAt (index : Fin 112) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 112) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 112) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 112) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 112) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.StreamOpen.RISCV64
