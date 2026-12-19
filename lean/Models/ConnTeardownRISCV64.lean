import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ConnTeardown

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf1010113, .ITYPE (3856,r 2,r 2,.ADDI), .ITYPE (3856,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨16, .base 0x0006b683, .LOAD (0,r 13,r 13,false,8), .LOAD (0,r 13,r 13,false,8)⟩,
   ⟨20, .base 0x02d13023, .STORE (32,r 13,r 2,8), .STORE (32,r 13,r 2,8)⟩,
   ⟨24, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨28, .base 0x02e13423, .STORE (40,r 14,r 2,8), .STORE (40,r 14,r 2,8)⟩,
   ⟨32, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨36, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨40, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨44, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨48, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨52, .base 0x5f073683, .LOAD (1520,r 14,r 13,false,8), .LOAD (1520,r 14,r 13,false,8)⟩,
   ⟨56, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨60, .base 0x12568663, .BTYPE (300,r 5,r 13,.BEQ), .BTYPE (300,r 5,r 13,.BEQ)⟩,
   ⟨64, .base 0x04d13c23, .STORE (88,r 13,r 2,8), .STORE (88,r 13,r 2,8)⟩,
   ⟨68, .base 0x52053783, .LOAD (1312,r 10,r 15,false,8), .LOAD (1312,r 10,r 15,false,8)⟩,
   ⟨72, .base 0x17000813, .ITYPE (368,r 0,r 16,.ADDI), .ITYPE (368,r 0,r 16,.ADDI)⟩,
   ⟨76, .base 0x030686b3, .MUL (r 16,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨80, .base 0x00f686b3, .RTYPE (r 15,r 13,r 13,.ADD), .RTYPE (r 15,r 13,r 13,.ADD)⟩,
   ⟨84, .base 0x04d13023, .STORE (64,r 13,r 2,8), .STORE (64,r 13,r 2,8)⟩,
   ⟨88, .base 0x00a686b3, .RTYPE (r 10,r 13,r 13,.ADD), .RTYPE (r 10,r 13,r 13,.ADD)⟩,
   ⟨92, .base 0x1386b803, .LOAD (312,r 13,r 16,false,8), .LOAD (312,r 13,r 16,false,8)⟩,
   ⟨96, .base 0x05013423, .STORE (72,r 16,r 2,8), .STORE (72,r 16,r 2,8)⟩,
   ⟨100, .base 0x1206b803, .LOAD (288,r 13,r 16,false,8), .LOAD (288,r 13,r 16,false,8)⟩,
   ⟨104, .base 0x05013823, .STORE (80,r 16,r 2,8), .STORE (80,r 16,r 2,8)⟩,
   ⟨108, .base 0x03013803, .LOAD (48,r 2,r 16,false,8), .LOAD (48,r 2,r 16,false,8)⟩,
   ⟨112, .base 0x07013023, .STORE (96,r 16,r 2,8), .STORE (96,r 16,r 2,8)⟩,
   ⟨116, .base 0x5f080813, .ITYPE (1520,r 16,r 16,.ADDI), .ITYPE (1520,r 16,r 16,.ADDI)⟩,
   ⟨120, .base 0x07013423, .STORE (104,r 16,r 2,8), .STORE (104,r 16,r 2,8)⟩,
   ⟨124, .base 0x5f873803, .LOAD (1528,r 14,r 16,false,8), .LOAD (1528,r 14,r 16,false,8)⟩,
   ⟨128, .base 0x0b013823, .STORE (176,r 16,r 2,8), .STORE (176,r 16,r 2,8)⟩,
   ⟨132, .base 0x60873803, .LOAD (1544,r 14,r 16,false,8), .LOAD (1544,r 14,r 16,false,8)⟩,
   ⟨136, .base 0x0b013c23, .STORE (184,r 16,r 2,8), .STORE (184,r 16,r 2,8)⟩,
   ⟨140, .base 0x5b873803, .LOAD (1464,r 14,r 16,false,8), .LOAD (1464,r 14,r 16,false,8)⟩,
   ⟨144, .base 0x0d013023, .STORE (192,r 16,r 2,8), .STORE (192,r 16,r 2,8)⟩,
   ⟨148, .base 0x0186b803, .LOAD (24,r 13,r 16,false,8), .LOAD (24,r 13,r 16,false,8)⟩,
   ⟨152, .base 0x09013023, .STORE (128,r 16,r 2,8), .STORE (128,r 16,r 2,8)⟩,
   ⟨156, .base 0x0606b803, .LOAD (96,r 13,r 16,false,8), .LOAD (96,r 13,r 16,false,8)⟩,
   ⟨160, .base 0x09013423, .STORE (136,r 16,r 2,8), .STORE (136,r 16,r 2,8)⟩,
   ⟨164, .base 0x0686b803, .LOAD (104,r 13,r 16,false,8), .LOAD (104,r 13,r 16,false,8)⟩,
   ⟨168, .base 0x09013823, .STORE (144,r 16,r 2,8), .STORE (144,r 16,r 2,8)⟩,
   ⟨172, .base 0x0006b803, .LOAD (0,r 13,r 16,false,8), .LOAD (0,r 13,r 16,false,8)⟩,
   ⟨176, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨180, .base 0x05813883, .LOAD (88,r 2,r 17,false,8), .LOAD (88,r 2,r 17,false,8)⟩,
   ⟨184, .base 0x0108e8b3, .RTYPE (r 16,r 17,r 17,.OR), .RTYPE (r 16,r 17,r 17,.OR)⟩,
   ⟨188, .base 0x0f113023, .STORE (224,r 17,r 2,8), .STORE (224,r 17,r 2,8)⟩,
   ⟨192, .base 0x02085813, .SHIFTIOP (32,r 16,r 16,.SRLI), .SHIFTIOP (32,r 16,r 16,.SRLI)⟩,
   ⟨196, .base 0x09013c23, .STORE (152,r 16,r 2,8), .STORE (152,r 16,r 2,8)⟩,
   ⟨200, .base 0x00700813, .ITYPE (7,r 0,r 16,.ADDI), .ITYPE (7,r 0,r 16,.ADDI)⟩,
   ⟨204, .base 0x0f013423, .STORE (232,r 16,r 2,8), .STORE (232,r 16,r 2,8)⟩,
   ⟨208, .base 0xfff00813, .ITYPE (4095,r 0,r 16,.ADDI), .ITYPE (4095,r 0,r 16,.ADDI)⟩,
   ⟨212, .base 0x0b013423, .STORE (168,r 16,r 2,8), .STORE (168,r 16,r 2,8)⟩,
   ⟨216, .base 0x0706b883, .LOAD (112,r 13,r 17,false,8), .LOAD (112,r 13,r 17,false,8)⟩,
   ⟨220, .base 0x0b113023, .STORE (160,r 17,r 2,8), .STORE (160,r 17,r 2,8)⟩,
   ⟨224, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨228, .base 0x07013823, .STORE (112,r 16,r 2,8), .STORE (112,r 16,r 2,8)⟩,
   ⟨232, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨236, .base 0x00588c63, .BTYPE (24,r 5,r 17,.BEQ), .BTYPE (24,r 5,r 17,.BEQ)⟩,
   ⟨240, .base 0x17000813, .ITYPE (368,r 0,r 16,.ADDI), .ITYPE (368,r 0,r 16,.ADDI)⟩,
   ⟨244, .base 0x030888b3, .MUL (r 16,r 17,r 17,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 17,r 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨248, .base 0x00f888b3, .RTYPE (r 15,r 17,r 17,.ADD), .RTYPE (r 15,r 17,r 17,.ADD)⟩,
   ⟨252, .base 0x07888893, .ITYPE (120,r 17,r 17,.ADDI), .ITYPE (120,r 17,r 17,.ADDI)⟩,
   ⟨256, .base 0x07113823, .STORE (112,r 17,r 2,8), .STORE (112,r 17,r 2,8)⟩,
   ⟨260, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨264, .base 0x07013c23, .STORE (120,r 16,r 2,8), .STORE (120,r 16,r 2,8)⟩,
   ⟨268, .base 0x0206b803, .LOAD (32,r 13,r 16,false,8), .LOAD (32,r 13,r 16,false,8)⟩,
   ⟨272, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨276, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨280, .base 0x04587063, .BTYPE (64,r 5,r 16,.BGEU), .BTYPE (64,r 5,r 16,.BGEU)⟩,
   ⟨284, .base 0x0386b803, .LOAD (56,r 13,r 16,false,8), .LOAD (56,r 13,r 16,false,8)⟩,
   ⟨288, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨292, .base 0x02580a63, .BTYPE (52,r 5,r 16,.BEQ), .BTYPE (52,r 5,r 16,.BEQ)⟩,
   ⟨296, .base 0x0b800893, .ITYPE (184,r 0,r 17,.ADDI), .ITYPE (184,r 0,r 17,.ADDI)⟩,
   ⟨300, .base 0x03180833, .MUL (r 17,r 16,r 16,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 16,r 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨304, .base 0x53053883, .LOAD (1328,r 10,r 17,false,8), .LOAD (1328,r 10,r 17,false,8)⟩,
   ⟨308, .base 0x01180833, .RTYPE (r 17,r 16,r 16,.ADD), .RTYPE (r 17,r 16,r 16,.ADD)⟩,
   ⟨312, .base 0x07013c23, .STORE (120,r 16,r 2,8), .STORE (120,r 16,r 2,8)⟩,
   ⟨316, .base 0x00a80833, .RTYPE (r 10,r 16,r 16,.ADD), .RTYPE (r 10,r 16,r 16,.ADD)⟩,
   ⟨320, .base 0x05083883, .LOAD (80,r 16,r 17,false,8), .LOAD (80,r 16,r 17,false,8)⟩,
   ⟨324, .base 0x0d113423, .STORE (200,r 17,r 2,8), .STORE (200,r 17,r 2,8)⟩,
   ⟨328, .base 0x05883883, .LOAD (88,r 16,r 17,false,8), .LOAD (88,r 16,r 17,false,8)⟩,
   ⟨332, .base 0x0d113823, .STORE (208,r 17,r 2,8), .STORE (208,r 17,r 2,8)⟩,
   ⟨336, .base 0x04883883, .LOAD (72,r 16,r 17,false,8), .LOAD (72,r 16,r 17,false,8)⟩,
   ⟨340, .base 0x0d113c23, .STORE (216,r 17,r 2,8), .STORE (216,r 17,r 2,8)⟩,
   ⟨344, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨348, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨352, .base 0xbc0ff0ef, .JAL (2094016,r 1), .JAL (2094016,r 1)⟩,
   ⟨356, .base 0xec5ff06f, .JAL (2096836,r 0), .JAL (2096836,r 0)⟩,
   ⟨360, .base 0x01073683, .LOAD (16,r 14,r 13,false,8), .LOAD (16,r 14,r 13,false,8)⟩,
   ⟨364, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨368, .base 0x12568063, .BTYPE (288,r 5,r 13,.BEQ), .BTYPE (288,r 5,r 13,.BEQ)⟩,
   ⟨372, .base 0xfff00793, .ITYPE (4095,r 0,r 15,.ADDI), .ITYPE (4095,r 0,r 15,.ADDI)⟩,
   ⟨376, .base 0x00f73823, .STORE (16,r 15,r 14,8), .STORE (16,r 15,r 14,8)⟩,
   ⟨380, .base 0x04d13023, .STORE (64,r 13,r 2,8), .STORE (64,r 13,r 2,8)⟩,
   ⟨384, .base 0x03013803, .LOAD (48,r 2,r 16,false,8), .LOAD (48,r 2,r 16,false,8)⟩,
   ⟨388, .base 0x05013423, .STORE (72,r 16,r 2,8), .STORE (72,r 16,r 2,8)⟩,
   ⟨392, .base 0x0b800793, .ITYPE (184,r 0,r 15,.ADDI), .ITYPE (184,r 0,r 15,.ADDI)⟩,
   ⟨396, .base 0x02f686b3, .MUL (r 15,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨400, .base 0x53053783, .LOAD (1328,r 10,r 15,false,8), .LOAD (1328,r 10,r 15,false,8)⟩,
   ⟨404, .base 0x00f686b3, .RTYPE (r 15,r 13,r 13,.ADD), .RTYPE (r 15,r 13,r 13,.ADD)⟩,
   ⟨408, .base 0x00a686b3, .RTYPE (r 10,r 13,r 13,.ADD), .RTYPE (r 10,r 13,r 13,.ADD)⟩,
   ⟨412, .base 0x02d13c23, .STORE (56,r 13,r 2,8), .STORE (56,r 13,r 2,8)⟩,
   ⟨416, .base 0x0086b783, .LOAD (8,r 13,r 15,false,8), .LOAD (8,r 13,r 15,false,8)⟩,
   ⟨420, .base 0x69000893, .ITYPE (1680,r 0,r 17,.ADDI), .ITYPE (1680,r 0,r 17,.ADDI)⟩,
   ⟨424, .base 0x031787b3, .MUL (r 17,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨428, .base 0x51053883, .LOAD (1296,r 10,r 17,false,8), .LOAD (1296,r 10,r 17,false,8)⟩,
   ⟨432, .base 0x011787b3, .RTYPE (r 17,r 15,r 15,.ADD), .RTYPE (r 17,r 15,r 15,.ADD)⟩,
   ⟨436, .base 0x15079a63, .BTYPE (340,r 16,r 15,.BNE), .BTYPE (340,r 16,r 15,.BNE)⟩,
   ⟨440, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨444, .base 0x05010613, .ITYPE (80,r 2,r 12,.ADDI), .ITYPE (80,r 2,r 12,.ADDI)⟩,
   ⟨448, .base 0xa60f10ef, .JAL (2036320,r 1), .JAL (2036320,r 1)⟩,
   ⟨452, .base 0x05013683, .LOAD (80,r 2,r 13,false,8), .LOAD (80,r 2,r 13,false,8)⟩,
   ⟨456, .base 0x06068c63, .BTYPE (120,r 0,r 13,.BEQ), .BTYPE (120,r 0,r 13,.BEQ)⟩,
   ⟨460, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨464, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨468, .base 0x51053783, .LOAD (1296,r 10,r 15,false,8), .LOAD (1296,r 10,r 15,false,8)⟩,
   ⟨472, .base 0x00068813, .ITYPE (0,r 13,r 16,.ADDI), .ITYPE (0,r 13,r 16,.ADDI)⟩,
   ⟨476, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨480, .base 0x000d97b7, .UTYPE (217,r 15,.LUI), .UTYPE (217,r 15,.LUI)⟩,
   ⟨484, .base 0xfd978793, .ITYPE (4057,r 15,r 15,.ADDI), .ITYPE (4057,r 15,r 15,.ADDI)⟩,
   ⟨488, .base 0x00d79793, .SHIFTIOP (13,r 15,r 15,.SLLI), .SHIFTIOP (13,r 15,r 15,.SLLI)⟩,
   ⟨492, .base 0xfb278793, .ITYPE (4018,r 15,r 15,.ADDI), .ITYPE (4018,r 15,r 15,.ADDI)⟩,
   ⟨496, .base 0x02f80833, .MUL (r 15,r 16,r 16,⟨.Low,.Signed,.Signed⟩), .MUL (r 15,r 16,r 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨500, .base 0x01b81813, .SHIFTIOP (27,r 16,r 16,.SLLI), .SHIFTIOP (27,r 16,r 16,.SLLI)⟩,
   ⟨504, .base 0x02085813, .SHIFTIOP (32,r 16,r 16,.SRLI), .SHIFTIOP (32,r 16,r 16,.SRLI)⟩,
   ⟨508, .base 0x01073423, .STORE (8,r 16,r 14,8), .STORE (8,r 16,r 14,8)⟩,
   ⟨512, .base 0x00a686b3, .RTYPE (r 10,r 13,r 13,.ADD), .RTYPE (r 10,r 13,r 13,.ADD)⟩,
   ⟨516, .base 0x0086b783, .LOAD (8,r 13,r 15,false,8), .LOAD (8,r 13,r 15,false,8)⟩,
   ⟨520, .base 0x0017f793, .ITYPE (1,r 15,r 15,.ANDI), .ITYPE (1,r 15,r 15,.ANDI)⟩,
   ⟨524, .base 0x04873803, .LOAD (72,r 14,r 16,false,8), .LOAD (72,r 14,r 16,false,8)⟩,
   ⟨528, .base 0xffe87813, .ITYPE (4094,r 16,r 16,.ANDI), .ITYPE (4094,r 16,r 16,.ANDI)⟩,
   ⟨532, .base 0x00f86833, .RTYPE (r 15,r 16,r 16,.OR), .RTYPE (r 15,r 16,r 16,.OR)⟩,
   ⟨536, .base 0x05073423, .STORE (72,r 16,r 14,8), .STORE (72,r 16,r 14,8)⟩,
   ⟨540, .base 0x0306b783, .LOAD (48,r 13,r 15,false,8), .LOAD (48,r 13,r 15,false,8)⟩,
   ⟨544, .base 0x06f73023, .STORE (96,r 15,r 14,8), .STORE (96,r 15,r 14,8)⟩,
   ⟨548, .base 0x0386b783, .LOAD (56,r 13,r 15,false,8), .LOAD (56,r 13,r 15,false,8)⟩,
   ⟨552, .base 0x06f73423, .STORE (104,r 15,r 14,8), .STORE (104,r 15,r 14,8)⟩,
   ⟨556, .base 0x0206b783, .LOAD (32,r 13,r 15,false,8), .LOAD (32,r 13,r 15,false,8)⟩,
   ⟨560, .base 0x06f73823, .STORE (112,r 15,r 14,8), .STORE (112,r 15,r 14,8)⟩,
   ⟨564, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨568, .base 0xde9f50ef, .JAL (2055656,r 1), .JAL (2055656,r 1)⟩,
   ⟨572, .base 0x0cc0006f, .JAL (204,r 0), .JAL (204,r 0)⟩,
   ⟨576, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨580, .base 0x02013683, .LOAD (32,r 2,r 13,false,8), .LOAD (32,r 2,r 13,false,8)⟩,
   ⟨584, .base 0x04d13423, .STORE (72,r 13,r 2,8), .STORE (72,r 13,r 2,8)⟩,
   ⟨588, .base 0x54853683, .LOAD (1352,r 10,r 13,false,8), .LOAD (1352,r 10,r 13,false,8)⟩,
   ⟨592, .base 0x04d13823, .STORE (80,r 13,r 2,8), .STORE (80,r 13,r 2,8)⟩,
   ⟨596, .base 0x04013703, .LOAD (64,r 2,r 14,false,8), .LOAD (64,r 2,r 14,false,8)⟩,
   ⟨600, .base 0x02e686b3, .MUL (r 14,r 13,r 13,⟨.Low,.Signed,.Signed⟩), .MUL (r 14,r 13,r 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨604, .base 0x00669693, .SHIFTIOP (6,r 13,r 13,.SLLI), .SHIFTIOP (6,r 13,r 13,.SLLI)⟩,
   ⟨608, .base 0x55053703, .LOAD (1360,r 10,r 14,false,8), .LOAD (1360,r 10,r 14,false,8)⟩,
   ⟨612, .base 0x00e686b3, .RTYPE (r 14,r 13,r 13,.ADD), .RTYPE (r 14,r 13,r 13,.ADD)⟩,
   ⟨616, .base 0x04d13c23, .STORE (88,r 13,r 2,8), .STORE (88,r 13,r 2,8)⟩,
   ⟨620, .base 0x54053703, .LOAD (1344,r 10,r 14,false,8), .LOAD (1344,r 10,r 14,false,8)⟩,
   ⟨624, .base 0x06e13023, .STORE (96,r 14,r 2,8), .STORE (96,r 14,r 2,8)⟩,
   ⟨628, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨632, .base 0x40a70733, .RTYPE (r 10,r 14,r 14,.SUB), .RTYPE (r 10,r 14,r 14,.SUB)⟩,
   ⟨636, .base 0x06e13423, .STORE (104,r 14,r 2,8), .STORE (104,r 14,r 2,8)⟩,
   ⟨640, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨644, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨648, .base 0xe98ff0ef, .JAL (2094744,r 1), .JAL (2094744,r 1)⟩,
   ⟨652, .base 0x07c0006f, .JAL (124,r 0), .JAL (124,r 0)⟩,
   ⟨656, .base 0x00873683, .LOAD (8,r 14,r 13,false,8), .LOAD (8,r 14,r 13,false,8)⟩,
   ⟨660, .base 0x00068793, .ITYPE (0,r 13,r 15,.ADDI), .ITYPE (0,r 13,r 15,.ADDI)⟩,
   ⟨664, .base 0x0017f793, .ITYPE (1,r 15,r 15,.ANDI), .ITYPE (1,r 15,r 15,.ANDI)⟩,
   ⟨668, .base 0x06078663, .BTYPE (108,r 0,r 15,.BEQ), .BTYPE (108,r 0,r 15,.BEQ)⟩,
   ⟨672, .base 0x00068793, .ITYPE (0,r 13,r 15,.ADDI), .ITYPE (0,r 13,r 15,.ADDI)⟩,
   ⟨676, .base 0x1007f793, .ITYPE (256,r 15,r 15,.ANDI), .ITYPE (256,r 15,r 15,.ANDI)⟩,
   ⟨680, .base 0x06079063, .BTYPE (96,r 0,r 15,.BNE), .BTYPE (96,r 0,r 15,.BNE)⟩,
   ⟨684, .base 0x1006e693, .ITYPE (256,r 13,r 13,.ORI), .ITYPE (256,r 13,r 13,.ORI)⟩,
   ⟨688, .base 0x00d73423, .STORE (8,r 13,r 14,8), .STORE (8,r 13,r 14,8)⟩,
   ⟨692, .base 0x02000793, .ITYPE (32,r 0,r 15,.ADDI), .ITYPE (32,r 0,r 15,.ADDI)⟩,
   ⟨696, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨700, .base 0x00900793, .ITYPE (9,r 0,r 15,.ADDI), .ITYPE (9,r 0,r 15,.ADDI)⟩,
   ⟨704, .base 0x04f13423, .STORE (72,r 15,r 2,8), .STORE (72,r 15,r 2,8)⟩,
   ⟨708, .base 0x01813503, .LOAD (24,r 2,r 10,false,8), .LOAD (24,r 2,r 10,false,8)⟩,
   ⟨712, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨716, .base 0xe25eb0ef, .JAL (2014756,r 1), .JAL (2014756,r 1)⟩,
   ⟨720, .base 0x02051c63, .BTYPE (56,r 0,r 10,.BNE), .BTYPE (56,r 0,r 10,.BNE)⟩,
   ⟨724, .base 0x01813683, .LOAD (24,r 2,r 13,false,8), .LOAD (24,r 2,r 13,false,8)⟩,
   ⟨728, .base 0x0086b783, .LOAD (8,r 13,r 15,false,8), .LOAD (8,r 13,r 15,false,8)⟩,
   ⟨732, .base 0x0106b803, .LOAD (16,r 13,r 16,false,8), .LOAD (16,r 13,r 16,false,8)⟩,
   ⟨736, .base 0x00f686b3, .RTYPE (r 15,r 13,r 13,.ADD), .RTYPE (r 15,r 13,r 13,.ADD)⟩,
   ⟨740, .base 0x010686b3, .RTYPE (r 16,r 13,r 13,.ADD), .RTYPE (r 16,r 13,r 13,.ADD)⟩,
   ⟨744, .base 0xfe068693, .ITYPE (4064,r 13,r 13,.ADDI), .ITYPE (4064,r 13,r 13,.ADDI)⟩,
   ⟨748, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨752, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨756, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨760, .base 0x01873783, .LOAD (24,r 14,r 15,false,8), .LOAD (24,r 14,r 15,false,8)⟩,
   ⟨764, .base 0x00f6b823, .STORE (16,r 15,r 13,8), .STORE (16,r 15,r 13,8)⟩,
   ⟨768, .base 0x02813783, .LOAD (40,r 2,r 15,false,8), .LOAD (40,r 2,r 15,false,8)⟩,
   ⟨772, .base 0x00f6bc23, .STORE (24,r 15,r 13,8), .STORE (24,r 15,r 13,8)⟩,
   ⟨776, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨780, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨784, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨788, .base 0x08073783, .LOAD (128,r 14,r 15,false,8), .LOAD (128,r 14,r 15,false,8)⟩,
   ⟨792, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨796, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨800, .base 0xb01eb0ef, .JAL (2013952,r 1), .JAL (2013952,r 1)⟩,
   ⟨804, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨808, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨812, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨816, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨820, .base 0x08f73023, .STORE (128,r 15,r 14,8), .STORE (128,r 15,r 14,8)⟩,
   ⟨824, .base 0x08f73423, .STORE (136,r 15,r 14,8), .STORE (136,r 15,r 14,8)⟩,
   ⟨828, .base 0x08f73c23, .STORE (152,r 15,r 14,8), .STORE (152,r 15,r 14,8)⟩,
   ⟨832, .base 0x64f73c23, .STORE (1624,r 15,r 14,8), .STORE (1624,r 15,r 14,8)⟩,
   ⟨836, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨840, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨844, .base 0x0f010113, .ITYPE (240,r 2,r 2,.ADDI), .ITYPE (240,r 2,r 2,.ADDI)⟩,
   ⟨848, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xf1010113,0x00113423,0x00a13823,0x00c13c23,0x0006b683,0x02d13023,0x0005b703,0x02e13423,0x0085b703,0x02e13823,0x01013503,0x03013703,0x00a70733,0x5f073683,0xfff00293,0x12568663,0x04d13c23,0x52053783,0x17000813,0x030686b3,0x00f686b3,0x04d13023,0x00a686b3,0x1386b803,0x05013423,0x1206b803,0x05013823,0x03013803,0x07013023,0x5f080813,0x07013423,0x5f873803,0x0b013823,0x60873803,0x0b013c23,0x5b873803,0x0d013023,0x0186b803,0x09013023,0x0606b803,0x09013423,0x0686b803,0x09013823,0x0006b803,0x02081813,0x05813883,0x0108e8b3,0x0f113023,0x02085813,0x09013c23,0x00700813,0x0f013423,0xfff00813,0x0b013423,0x0706b883,0x0b113023,0x00000813,0x07013823,0xfff00293,0x00588c63,0x17000813,0x030888b3,0x00f888b3,0x07888893,0x07113823,0x00000813,0x07013c23,0x0206b803,0xfff80813,0x00200293,0x04587063,0x0386b803,0xfff00293,0x02580a63,0x0b800893,0x03180833,0x53053883,0x01180833,0x07013c23,0x00a80833,0x05083883,0x0d113423,0x05883883,0x0d113823,0x04883883,0x0d113c23,0x04010593,0x01813603,0xbc0ff0ef,0xec5ff06f,0x01073683,0xfff00293,0x12568063,0xfff00793,0x00f73823,0x04d13023,0x03013803,0x05013423,0x0b800793,0x02f686b3,0x53053783,0x00f686b3,0x00a686b3,0x02d13c23,0x0086b783,0x69000893,0x031787b3,0x51053883,0x011787b3,0x15079a63,0x04010593,0x05010613,0xa60f10ef,0x05013683,0x06068c63,0x01013503,0x03813703,0x51053783,0x00068813,0x40f80833,0x000d97b7,0xfd978793,0x00d79793,0xfb278793,0x02f80833,0x01b81813,0x02085813,0x01073423,0x00a686b3,0x0086b783,0x0017f793,0x04873803,0xffe87813,0x00f86833,0x05073423,0x0306b783,0x06f73023,0x0386b783,0x06f73423,0x0206b783,0x06f73823,0x04010593,0xde9f50ef,0x0cc0006f,0x01013503,0x02013683,0x04d13423,0x54853683,0x04d13823,0x04013703,0x02e686b3,0x00669693,0x55053703,0x00e686b3,0x04d13c23,0x54053703,0x06e13023,0x03813703,0x40a70733,0x06e13423,0x04010593,0x01813603,0xe98ff0ef,0x07c0006f,0x00873683,0x00068793,0x0017f793,0x06078663,0x00068793,0x1007f793,0x06079063,0x1006e693,0x00d73423,0x02000793,0x04f13023,0x00900793,0x04f13423,0x01813503,0x04010593,0xe25eb0ef,0x02051c63,0x01813683,0x0086b783,0x0106b803,0x00f686b3,0x010686b3,0xfe068693,0x01013503,0x03013703,0x00a70733,0x01873783,0x00f6b823,0x02813783,0x00f6bc23,0x01013503,0x03013703,0x00a70733,0x08073783,0x04f13023,0x04010593,0xb01eb0ef,0x01013503,0x03013703,0x00a70733,0x00000793,0x08f73023,0x08f73423,0x08f73c23,0x64f73c23,0x00000513,0x00813083,0x0f010113,0x00008067]

def image : List (BitVec 8) :=
  words.flatMap (fun w => (YamuxHeader.RISCV64.Encoding.base w).bytes)

theorem imagePartition : sites.flatMap (·.encoding.bytes) = image := by
  decide +kernel

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .CSRReg (1, source, .Regidx 0, .CSRRS) => Libp2p.RISCV64.FFlags.csrSetFFlags source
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

def executableExtent : Nat := 852

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 5 => s.regs.get? .x5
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

def siteAt (index : Fin 213) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 213) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 213) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 213) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 213) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ConnTeardown.RISCV64
