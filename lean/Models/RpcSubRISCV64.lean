import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.RpcSubTypes

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xd8010113, .ITYPE (3456,r 2,r 2,.ADDI), .ITYPE (3456,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,r 12,r 2,8), .STORE (32,r 12,r 2,8)⟩,
   ⟨20, .base 0x02d13423, .STORE (40,r 13,r 2,8), .STORE (40,r 13,r 2,8)⟩,
   ⟨24, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨28, .base 0x53053703, .LOAD (1328,r 10,r 14,false,8), .LOAD (1328,r 10,r 14,false,8)⟩,
   ⟨32, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨36, .base 0x00078813, .ITYPE (0,r 15,r 16,.ADDI), .ITYPE (0,r 15,r 16,.ADDI)⟩,
   ⟨40, .base 0x0b800893, .ITYPE (184,r 0,r 17,.ADDI), .ITYPE (184,r 0,r 17,.ADDI)⟩,
   ⟨44, .base 0x03180833, .MUL (r 17,r 16,r 16,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 16,r 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨48, .base 0x01070733, .RTYPE (r 16,r 14,r 14,.ADD), .RTYPE (r 16,r 14,r 14,.ADD)⟩,
   ⟨52, .base 0x00073803, .LOAD (0,r 14,r 16,false,8), .LOAD (0,r 14,r 16,false,8)⟩,
   ⟨56, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨60, .base 0x00f86833, .RTYPE (r 15,r 16,r 16,.OR), .RTYPE (r 15,r 16,r 16,.OR)⟩,
   ⟨64, .base 0x03013823, .STORE (48,r 16,r 2,8), .STORE (48,r 16,r 2,8)⟩,
   ⟨68, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨72, .base 0x02e13c23, .STORE (56,r 14,r 2,8), .STORE (56,r 14,r 2,8)⟩,
   ⟨76, .base 0x0105b783, .LOAD (16,r 11,r 15,false,8), .LOAD (16,r 11,r 15,false,8)⟩,
   ⟨80, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨84, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨88, .base 0x05013423, .STORE (72,r 16,r 2,8), .STORE (72,r 16,r 2,8)⟩,
   ⟨92, .base 0x05013823, .STORE (80,r 16,r 2,8), .STORE (80,r 16,r 2,8)⟩,
   ⟨96, .base 0x07013c23, .STORE (120,r 16,r 2,8), .STORE (120,r 16,r 2,8)⟩,
   ⟨100, .base 0x09013023, .STORE (128,r 16,r 2,8), .STORE (128,r 16,r 2,8)⟩,
   ⟨104, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨108, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨112, .base 0x00e50533, .RTYPE (r 14,r 10,r 10,.ADD), .RTYPE (r 14,r 10,r 10,.ADD)⟩,
   ⟨116, .base 0xff857513, .ITYPE (4088,r 10,r 10,.ANDI), .ITYPE (4088,r 10,r 10,.ANDI)⟩,
   ⟨120, .base 0x00777713, .ITYPE (7,r 14,r 14,.ANDI), .ITYPE (7,r 14,r 14,.ANDI)⟩,
   ⟨124, .base 0x08e13823, .STORE (144,r 14,r 2,8), .STORE (144,r 14,r 2,8)⟩,
   ⟨128, .base 0x04013783, .LOAD (64,r 2,r 15,false,8), .LOAD (64,r 2,r 15,false,8)⟩,
   ⟨132, .base 0x08f13c23, .STORE (152,r 15,r 2,8), .STORE (152,r 15,r 2,8)⟩,
   ⟨136, .base 0x09010593, .ITYPE (144,r 2,r 11,.ADDI), .ITYPE (144,r 2,r 11,.ADDI)⟩,
   ⟨140, .base 0xde4fa0ef, .JAL (2074084,r 1), .JAL (2074084,r 1)⟩,
   ⟨144, .base 0x09013703, .LOAD (144,r 2,r 14,false,8), .LOAD (144,r 2,r 14,false,8)⟩,
   ⟨148, .base 0x0a070263, .BTYPE (164,r 0,r 14,.BEQ), .BTYPE (164,r 0,r 14,.BEQ)⟩,
   ⟨152, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨156, .base 0x30571063, .BTYPE (768,r 5,r 14,.BNE), .BTYPE (768,r 5,r 14,.BNE)⟩,
   ⟨160, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨164, .base 0x04013783, .LOAD (64,r 2,r 15,false,8), .LOAD (64,r 2,r 15,false,8)⟩,
   ⟨168, .base 0x0b813803, .LOAD (184,r 2,r 16,false,8), .LOAD (184,r 2,r 16,false,8)⟩,
   ⟨172, .base 0x410787b3, .RTYPE (r 16,r 15,r 15,.SUB), .RTYPE (r 16,r 15,r 15,.SUB)⟩,
   ⟨176, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨180, .base 0x00e80833, .RTYPE (r 14,r 16,r 16,.ADD), .RTYPE (r 14,r 16,r 16,.ADD)⟩,
   ⟨184, .base 0x03013c23, .STORE (56,r 16,r 2,8), .STORE (56,r 16,r 2,8)⟩,
   ⟨188, .base 0x09813783, .LOAD (152,r 2,r 15,false,8), .LOAD (152,r 2,r 15,false,8)⟩,
   ⟨192, .base 0x0a013803, .LOAD (160,r 2,r 16,false,8), .LOAD (160,r 2,r 16,false,8)⟩,
   ⟨196, .base 0x0a813883, .LOAD (168,r 2,r 17,false,8), .LOAD (168,r 2,r 17,false,8)⟩,
   ⟨200, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨204, .base 0x02579063, .BTYPE (32,r 5,r 15,.BNE), .BTYPE (32,r 5,r 15,.BNE)⟩,
   ⟨208, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨212, .base 0xf8581ae3, .BTYPE (8084,r 5,r 16,.BNE), .BTYPE (8084,r 5,r 16,.BNE)⟩,
   ⟨216, .base 0x01170733, .RTYPE (r 17,r 14,r 14,.ADD), .RTYPE (r 17,r 14,r 14,.ADD)⟩,
   ⟨220, .base 0x06e13c23, .STORE (120,r 14,r 2,8), .STORE (120,r 14,r 2,8)⟩,
   ⟨224, .base 0x0b013883, .LOAD (176,r 2,r 17,false,8), .LOAD (176,r 2,r 17,false,8)⟩,
   ⟨228, .base 0x09113023, .STORE (128,r 17,r 2,8), .STORE (128,r 17,r 2,8)⟩,
   ⟨232, .base 0xf81ff06f, .JAL (2097024,r 0), .JAL (2097024,r 0)⟩,
   ⟨236, .base 0xf6081ee3, .BTYPE (8060,r 0,r 16,.BNE), .BTYPE (8060,r 0,r 16,.BNE)⟩,
   ⟨240, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨244, .base 0x00579a63, .BTYPE (20,r 5,r 15,.BNE), .BTYPE (20,r 5,r 15,.BNE)⟩,
   ⟨248, .base 0x00088463, .BTYPE (8,r 0,r 17,.BEQ), .BTYPE (8,r 0,r 17,.BEQ)⟩,
   ⟨252, .base 0x00100893, .ITYPE (1,r 0,r 17,.ADDI), .ITYPE (1,r 0,r 17,.ADDI)⟩,
   ⟨256, .base 0x05113423, .STORE (72,r 17,r 2,8), .STORE (72,r 17,r 2,8)⟩,
   ⟨260, .base 0xf65ff06f, .JAL (2096996,r 0), .JAL (2096996,r 0)⟩,
   ⟨264, .base 0xf60880e3, .BTYPE (8032,r 0,r 17,.BEQ), .BTYPE (8032,r 0,r 17,.BEQ)⟩,
   ⟨268, .base 0x00300293, .ITYPE (3,r 0,r 5,.ADDI), .ITYPE (3,r 0,r 5,.ADDI)⟩,
   ⟨272, .base 0x00579863, .BTYPE (16,r 5,r 15,.BNE), .BTYPE (16,r 5,r 15,.BNE)⟩,
   ⟨276, .base 0x01800893, .ITYPE (24,r 0,r 17,.ADDI), .ITYPE (24,r 0,r 17,.ADDI)⟩,
   ⟨280, .base 0x05113823, .STORE (80,r 17,r 2,8), .STORE (80,r 17,r 2,8)⟩,
   ⟨284, .base 0xf4dff06f, .JAL (2096972,r 0), .JAL (2096972,r 0)⟩,
   ⟨288, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨292, .base 0xf45792e3, .BTYPE (8004,r 5,r 15,.BNE), .BTYPE (8004,r 5,r 15,.BNE)⟩,
   ⟨296, .base 0x05013883, .LOAD (80,r 2,r 17,false,8), .LOAD (80,r 2,r 17,false,8)⟩,
   ⟨300, .base 0x0108e893, .ITYPE (16,r 17,r 17,.ORI), .ITYPE (16,r 17,r 17,.ORI)⟩,
   ⟨304, .base 0x05113823, .STORE (80,r 17,r 2,8), .STORE (80,r 17,r 2,8)⟩,
   ⟨308, .base 0xf35ff06f, .JAL (2096948,r 0), .JAL (2096948,r 0)⟩,
   ⟨312, .base 0x08013803, .LOAD (128,r 2,r 16,false,8), .LOAD (128,r 2,r 16,false,8)⟩,
   ⟨316, .base 0x26080063, .BTYPE (608,r 0,r 16,.BEQ), .BTYPE (608,r 0,r 16,.BEQ)⟩,
   ⟨320, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨324, .base 0x24587c63, .BTYPE (600,r 5,r 16,.BGEU), .BTYPE (600,r 5,r 16,.BGEU)⟩,
   ⟨328, .base 0x01013703, .LOAD (16,r 2,r 14,false,8), .LOAD (16,r 2,r 14,false,8)⟩,
   ⟨332, .base 0x07813783, .LOAD (120,r 2,r 15,false,8), .LOAD (120,r 2,r 15,false,8)⟩,
   ⟨336, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨340, .base 0x0d010793, .ITYPE (208,r 2,r 15,.ADDI), .ITYPE (208,r 2,r 15,.ADDI)⟩,
   ⟨344, .base 0x0d013023, .STORE (192,r 16,r 2,8), .STORE (192,r 16,r 2,8)⟩,
   ⟨348, .base 0x00074883, .LOAD (0,r 14,r 17,true,1), .LOAD (0,r 14,r 17,true,1)⟩,
   ⟨352, .base 0x01178023, .STORE (0,r 17,r 15,1), .STORE (0,r 17,r 15,1)⟩,
   ⟨356, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨360, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨364, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨368, .base 0xfe0816e3, .BTYPE (8172,r 0,r 16,.BNE), .BTYPE (8172,r 0,r 16,.BNE)⟩,
   ⟨372, .base 0x0d010513, .ITYPE (208,r 2,r 10,.ADDI), .ITYPE (208,r 2,r 10,.ADDI)⟩,
   ⟨376, .base 0x0c010593, .ITYPE (192,r 2,r 11,.ADDI), .ITYPE (192,r 2,r 11,.ADDI)⟩,
   ⟨380, .base 0x0c810613, .ITYPE (200,r 2,r 12,.ADDI), .ITYPE (200,r 2,r 12,.ADDI)⟩,
   ⟨384, .base 0xde1ea0ef, .JAL (2010592,r 1), .JAL (2010592,r 1)⟩,
   ⟨388, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨392, .base 0x0c010593, .ITYPE (192,r 2,r 11,.ADDI), .ITYPE (192,r 2,r 11,.ADDI)⟩,
   ⟨396, .base 0x1d010613, .ITYPE (464,r 2,r 12,.ADDI), .ITYPE (464,r 2,r 12,.ADDI)⟩,
   ⟨400, .base 0xed0f30ef, .JAL (2045648,r 1), .JAL (2045648,r 1)⟩,
   ⟨404, .base 0x1d013703, .LOAD (464,r 2,r 14,false,8), .LOAD (464,r 2,r 14,false,8)⟩,
   ⟨408, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨412, .base 0x02571e63, .BTYPE (60,r 5,r 14,.BNE), .BTYPE (60,r 5,r 14,.BNE)⟩,
   ⟨416, .base 0x04813803, .LOAD (72,r 2,r 16,false,8), .LOAD (72,r 2,r 16,false,8)⟩,
   ⟨420, .base 0x1e080c63, .BTYPE (504,r 0,r 16,.BEQ), .BTYPE (504,r 0,r 16,.BEQ)⟩,
   ⟨424, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨428, .base 0x54053783, .LOAD (1344,r 10,r 15,false,8), .LOAD (1344,r 10,r 15,false,8)⟩,
   ⟨432, .base 0x00a787b3, .RTYPE (r 10,r 15,r 15,.ADD), .RTYPE (r 10,r 15,r 15,.ADD)⟩,
   ⟨436, .base 0x54853803, .LOAD (1352,r 10,r 16,false,8), .LOAD (1352,r 10,r 16,false,8)⟩,
   ⟨440, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨444, .base 0x1e080063, .BTYPE (480,r 0,r 16,.BEQ), .BTYPE (480,r 0,r 16,.BEQ)⟩,
   ⟨448, .base 0x0007b883, .LOAD (0,r 15,r 17,false,8), .LOAD (0,r 15,r 17,false,8)⟩,
   ⟨452, .base 0x00088a63, .BTYPE (20,r 0,r 17,.BEQ), .BTYPE (20,r 0,r 17,.BEQ)⟩,
   ⟨456, .base 0x1c878793, .ITYPE (456,r 15,r 15,.ADDI), .ITYPE (456,r 15,r 15,.ADDI)⟩,
   ⟨460, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨464, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨468, .base 0xfe9ff06f, .JAL (2097128,r 0), .JAL (2097128,r 0)⟩,
   ⟨472, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨476, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨480, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨484, .base 0x54853803, .LOAD (1352,r 10,r 16,false,8), .LOAD (1352,r 10,r 16,false,8)⟩,
   ⟨488, .base 0x030787b3, .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 15,r 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨492, .base 0x00e787b3, .RTYPE (r 14,r 15,r 15,.ADD), .RTYPE (r 14,r 15,r 15,.ADD)⟩,
   ⟨496, .base 0x00679793, .SHIFTIOP (6,r 15,r 15,.SLLI), .SHIFTIOP (6,r 15,r 15,.SLLI)⟩,
   ⟨500, .base 0x55053803, .LOAD (1360,r 10,r 16,false,8), .LOAD (1360,r 10,r 16,false,8)⟩,
   ⟨504, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨508, .base 0x00a787b3, .RTYPE (r 10,r 15,r 15,.ADD), .RTYPE (r 10,r 15,r 15,.ADD)⟩,
   ⟨512, .base 0x06f13023, .STORE (96,r 15,r 2,8), .STORE (96,r 15,r 2,8)⟩,
   ⟨516, .base 0x1c800893, .ITYPE (456,r 0,r 17,.ADDI), .ITYPE (456,r 0,r 17,.ADDI)⟩,
   ⟨520, .base 0x03170733, .MUL (r 17,r 14,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 14,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨524, .base 0x54053803, .LOAD (1344,r 10,r 16,false,8), .LOAD (1344,r 10,r 16,false,8)⟩,
   ⟨528, .base 0x01070733, .RTYPE (r 16,r 14,r 14,.ADD), .RTYPE (r 16,r 14,r 14,.ADD)⟩,
   ⟨532, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨536, .base 0x06e13423, .STORE (104,r 14,r 2,8), .STORE (104,r 14,r 2,8)⟩,
   ⟨540, .base 0x0007b803, .LOAD (0,r 15,r 16,false,8), .LOAD (0,r 15,r 16,false,8)⟩,
   ⟨544, .base 0x00187813, .ITYPE (1,r 16,r 16,.ANDI), .ITYPE (1,r 16,r 16,.ANDI)⟩,
   ⟨548, .base 0x04813883, .LOAD (72,r 2,r 17,false,8), .LOAD (72,r 2,r 17,false,8)⟩,
   ⟨552, .base 0x01181663, .BTYPE (12,r 17,r 16,.BNE), .BTYPE (12,r 17,r 16,.BNE)⟩,
   ⟨556, .base 0x16088863, .BTYPE (368,r 0,r 17,.BEQ), .BTYPE (368,r 0,r 17,.BEQ)⟩,
   ⟨560, .base 0x0a80006f, .JAL (168,r 0), .JAL (168,r 0)⟩,
   ⟨564, .base 0x03113c23, .STORE (56,r 17,r 2,8), .STORE (56,r 17,r 2,8)⟩,
   ⟨568, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨572, .base 0x0b010593, .ITYPE (176,r 2,r 11,.ADDI), .ITYPE (176,r 2,r 11,.ADDI)⟩,
   ⟨576, .base 0x03010613, .ITYPE (48,r 2,r 12,.ADDI), .ITYPE (48,r 2,r 12,.ADDI)⟩,
   ⟨580, .base 0xe3cf50ef, .JAL (2053692,r 1), .JAL (2053692,r 1)⟩,
   ⟨584, .base 0x14051c63, .BTYPE (344,r 0,r 10,.BNE), .BTYPE (344,r 0,r 10,.BNE)⟩,
   ⟨588, .base 0x04813803, .LOAD (72,r 2,r 16,false,8), .LOAD (72,r 2,r 16,false,8)⟩,
   ⟨592, .base 0x0a080463, .BTYPE (168,r 0,r 16,.BEQ), .BTYPE (168,r 0,r 16,.BEQ)⟩,
   ⟨596, .base 0x1d013803, .LOAD (464,r 2,r 16,false,8), .LOAD (464,r 2,r 16,false,8)⟩,
   ⟨600, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨604, .base 0x06581663, .BTYPE (108,r 5,r 16,.BNE), .BTYPE (108,r 5,r 16,.BNE)⟩,
   ⟨608, .base 0x06813703, .LOAD (104,r 2,r 14,false,8), .LOAD (104,r 2,r 14,false,8)⟩,
   ⟨612, .base 0x00100893, .ITYPE (1,r 0,r 17,.ADDI), .ITYPE (1,r 0,r 17,.ADDI)⟩,
   ⟨616, .base 0x01173023, .STORE (0,r 17,r 14,8), .STORE (0,r 17,r 14,8)⟩,
   ⟨620, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨624, .base 0x01173423, .STORE (8,r 17,r 14,8), .STORE (8,r 17,r 14,8)⟩,
   ⟨628, .base 0x08013803, .LOAD (128,r 2,r 16,false,8), .LOAD (128,r 2,r 16,false,8)⟩,
   ⟨632, .base 0x01073823, .STORE (16,r 16,r 14,8), .STORE (16,r 16,r 14,8)⟩,
   ⟨636, .base 0x0c813803, .LOAD (200,r 2,r 16,false,8), .LOAD (200,r 2,r 16,false,8)⟩,
   ⟨640, .base 0x01073c23, .STORE (24,r 16,r 14,8), .STORE (24,r 16,r 14,8)⟩,
   ⟨644, .base 0x00070793, .ITYPE (0,r 14,r 15,.ADDI), .ITYPE (0,r 14,r 15,.ADDI)⟩,
   ⟨648, .base 0x02078793, .ITYPE (32,r 15,r 15,.ADDI), .ITYPE (32,r 15,r 15,.ADDI)⟩,
   ⟨652, .base 0x03500813, .ITYPE (53,r 0,r 16,.ADDI), .ITYPE (53,r 0,r 16,.ADDI)⟩,
   ⟨656, .base 0x0117b023, .STORE (0,r 17,r 15,8), .STORE (0,r 17,r 15,8)⟩,
   ⟨660, .base 0x00878793, .ITYPE (8,r 15,r 15,.ADDI), .ITYPE (8,r 15,r 15,.ADDI)⟩,
   ⟨664, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨668, .base 0xfe081ae3, .BTYPE (8180,r 0,r 16,.BNE), .BTYPE (8180,r 0,r 16,.BNE)⟩,
   ⟨672, .base 0x00070793, .ITYPE (0,r 14,r 15,.ADDI), .ITYPE (0,r 14,r 15,.ADDI)⟩,
   ⟨676, .base 0x02078793, .ITYPE (32,r 15,r 15,.ADDI), .ITYPE (32,r 15,r 15,.ADDI)⟩,
   ⟨680, .base 0x0d010713, .ITYPE (208,r 2,r 14,.ADDI), .ITYPE (208,r 2,r 14,.ADDI)⟩,
   ⟨684, .base 0x08013803, .LOAD (128,r 2,r 16,false,8), .LOAD (128,r 2,r 16,false,8)⟩,
   ⟨688, .base 0x00074883, .LOAD (0,r 14,r 17,true,1), .LOAD (0,r 14,r 17,true,1)⟩,
   ⟨692, .base 0x01178023, .STORE (0,r 17,r 15,1), .STORE (0,r 17,r 15,1)⟩,
   ⟨696, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨700, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨704, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨708, .base 0xfe0816e3, .BTYPE (8172,r 0,r 16,.BNE), .BTYPE (8172,r 0,r 16,.BNE)⟩,
   ⟨712, .base 0x06813703, .LOAD (104,r 2,r 14,false,8), .LOAD (104,r 2,r 14,false,8)⟩,
   ⟨716, .base 0x13873783, .LOAD (312,r 14,r 15,false,8), .LOAD (312,r 14,r 15,false,8)⟩,
   ⟨720, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨724, .base 0x12f73c23, .STORE (312,r 15,r 14,8), .STORE (312,r 15,r 14,8)⟩,
   ⟨728, .base 0x06013783, .LOAD (96,r 2,r 15,false,8), .LOAD (96,r 2,r 15,false,8)⟩,
   ⟨732, .base 0x0007b803, .LOAD (0,r 15,r 16,false,8), .LOAD (0,r 15,r 16,false,8)⟩,
   ⟨736, .base 0xfe787813, .ITYPE (4071,r 16,r 16,.ANDI), .ITYPE (4071,r 16,r 16,.ANDI)⟩,
   ⟨740, .base 0x05013883, .LOAD (80,r 2,r 17,false,8), .LOAD (80,r 2,r 17,false,8)⟩,
   ⟨744, .base 0x01186833, .RTYPE (r 17,r 16,r 16,.OR), .RTYPE (r 17,r 16,r 16,.OR)⟩,
   ⟨748, .base 0x00186813, .ITYPE (1,r 16,r 16,.ORI), .ITYPE (1,r 16,r 16,.ORI)⟩,
   ⟨752, .base 0x0107b023, .STORE (0,r 16,r 15,8), .STORE (0,r 16,r 15,8)⟩,
   ⟨756, .base 0x0a80006f, .JAL (168,r 0), .JAL (168,r 0)⟩,
   ⟨760, .base 0x06013503, .LOAD (96,r 2,r 10,false,8), .LOAD (96,r 2,r 10,false,8)⟩,
   ⟨764, .base 0x00053803, .LOAD (0,r 10,r 16,false,8), .LOAD (0,r 10,r 16,false,8)⟩,
   ⟨768, .base 0x00287813, .ITYPE (2,r 16,r 16,.ANDI), .ITYPE (2,r 16,r 16,.ANDI)⟩,
   ⟨772, .base 0x04080263, .BTYPE (68,r 0,r 16,.BEQ), .BTYPE (68,r 0,r 16,.BEQ)⟩,
   ⟨776, .base 0x06813583, .LOAD (104,r 2,r 11,false,8), .LOAD (104,r 2,r 11,false,8)⟩,
   ⟨780, .base 0x02813603, .LOAD (40,r 2,r 12,false,8), .LOAD (40,r 2,r 12,false,8)⟩,
   ⟨784, .base 0x01013683, .LOAD (16,r 2,r 13,false,8), .LOAD (16,r 2,r 13,false,8)⟩,
   ⟨788, .base 0x39868693, .ITYPE (920,r 13,r 13,.ADDI), .ITYPE (920,r 13,r 13,.ADDI)⟩,
   ⟨792, .base 0x00000293, .ITYPE (0,r 0,r 5,.ADDI), .ITYPE (0,r 0,r 5,.ADDI)⟩,
   ⟨796, .base 0x00000313, .ITYPE (0,r 0,r 6,.ADDI), .ITYPE (0,r 0,r 6,.ADDI)⟩,
   ⟨800, .base 0x00000393, .ITYPE (0,r 0,r 7,.ADDI), .ITYPE (0,r 0,r 7,.ADDI)⟩,
   ⟨804, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨808, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨812, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨816, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨820, .base 0x00000e13, .ITYPE (0,r 0,r 28,.ADDI), .ITYPE (0,r 0,r 28,.ADDI)⟩,
   ⟨824, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨828, .base 0x00000f13, .ITYPE (0,r 0,r 30,.ADDI), .ITYPE (0,r 0,r 30,.ADDI)⟩,
   ⟨832, .base 0x00000f93, .ITYPE (0,r 0,r 31,.ADDI), .ITYPE (0,r 0,r 31,.ADDI)⟩,
   ⟨836, .base 0xebcf60ef, .JAL (2057916,r 1), .JAL (2057916,r 1)⟩,
   ⟨840, .base 0x06013503, .LOAD (96,r 2,r 10,false,8), .LOAD (96,r 2,r 10,false,8)⟩,
   ⟨844, .base 0x06813583, .LOAD (104,r 2,r 11,false,8), .LOAD (104,r 2,r 11,false,8)⟩,
   ⟨848, .base 0x00053703, .LOAD (0,r 10,r 14,false,8), .LOAD (0,r 10,r 14,false,8)⟩,
   ⟨852, .base 0x00070793, .ITYPE (0,r 14,r 15,.ADDI), .ITYPE (0,r 14,r 15,.ADDI)⟩,
   ⟨856, .base 0x0027d793, .SHIFTIOP (2,r 15,r 15,.SRLI), .SHIFTIOP (2,r 15,r 15,.SRLI)⟩,
   ⟨860, .base 0x0017f793, .ITYPE (1,r 15,r 15,.ANDI), .ITYPE (1,r 15,r 15,.ANDI)⟩,
   ⟨864, .base 0x1285b803, .LOAD (296,r 11,r 16,false,8), .LOAD (296,r 11,r 16,false,8)⟩,
   ⟨868, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨872, .base 0x1305b423, .STORE (296,r 16,r 11,8), .STORE (296,r 16,r 11,8)⟩,
   ⟨876, .base 0xfe077713, .ITYPE (4064,r 14,r 14,.ANDI), .ITYPE (4064,r 14,r 14,.ANDI)⟩,
   ⟨880, .base 0x00e53023, .STORE (0,r 14,r 10,8), .STORE (0,r 14,r 10,8)⟩,
   ⟨884, .base 0x1385b783, .LOAD (312,r 11,r 15,false,8), .LOAD (312,r 11,r 15,false,8)⟩,
   ⟨888, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨892, .base 0x12f5bc23, .STORE (312,r 15,r 11,8), .STORE (312,r 15,r 11,8)⟩,
   ⟨896, .base 0x0085b703, .LOAD (8,r 11,r 14,false,8), .LOAD (8,r 11,r 14,false,8)⟩,
   ⟨900, .base 0x1205b883, .LOAD (288,r 11,r 17,false,8), .LOAD (288,r 11,r 17,false,8)⟩,
   ⟨904, .base 0x01176733, .RTYPE (r 17,r 14,r 14,.OR), .RTYPE (r 17,r 14,r 14,.OR)⟩,
   ⟨908, .base 0x01076733, .RTYPE (r 16,r 14,r 14,.OR), .RTYPE (r 16,r 14,r 14,.OR)⟩,
   ⟨912, .base 0x00f76733, .RTYPE (r 15,r 14,r 14,.OR), .RTYPE (r 15,r 14,r 14,.OR)⟩,
   ⟨916, .base 0x00071463, .BTYPE (8,r 0,r 14,.BNE), .BTYPE (8,r 0,r 14,.BNE)⟩,
   ⟨920, .base 0x00e5b023, .STORE (0,r 14,r 11,8), .STORE (0,r 14,r 11,8)⟩,
   ⟨924, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨928, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨932, .base 0x28010113, .ITYPE (640,r 2,r 2,.ADDI), .ITYPE (640,r 2,r 2,.ADDI)⟩,
   ⟨936, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xd8010113,0x00113423,0x00a13823,0x00b13c23,0x02c13023,0x02d13423,0x0005b783,0x53053703,0x00a70733,0x00078813,0x0b800893,0x03180833,0x01070733,0x00073803,0x02081813,0x00f86833,0x03013823,0x0085b703,0x02e13c23,0x0105b783,0x04f13023,0x00000813,0x05013423,0x05013823,0x07013c23,0x09013023,0x01013503,0x03813703,0x00e50533,0xff857513,0x00777713,0x08e13823,0x04013783,0x08f13c23,0x09010593,0xde4fa0ef,0x09013703,0x0a070263,0x00100293,0x30571063,0x03813703,0x04013783,0x0b813803,0x410787b3,0x04f13023,0x00e80833,0x03013c23,0x09813783,0x0a013803,0x0a813883,0x00200293,0x02579063,0x00200293,0xf8581ae3,0x01170733,0x06e13c23,0x0b013883,0x09113023,0xf81ff06f,0xf6081ee3,0x00100293,0x00579a63,0x00088463,0x00100893,0x05113423,0xf65ff06f,0xf60880e3,0x00300293,0x00579863,0x01800893,0x05113823,0xf4dff06f,0x00400293,0xf45792e3,0x05013883,0x0108e893,0x05113823,0xf35ff06f,0x08013803,0x26080063,0x10100293,0x24587c63,0x01013703,0x07813783,0x00f70733,0x0d010793,0x0d013023,0x00074883,0x01178023,0x00170713,0x00178793,0xfff80813,0xfe0816e3,0x0d010513,0x0c010593,0x0c810613,0xde1ea0ef,0x01013503,0x0c010593,0x1d010613,0xed0f30ef,0x1d013703,0xfff00293,0x02571e63,0x04813803,0x1e080c63,0x01013503,0x54053783,0x00a787b3,0x54853803,0x00000713,0x1e080063,0x0007b883,0x00088a63,0x1c878793,0x00170713,0xfff80813,0xfe9ff06f,0x01013503,0x01813583,0x0005b783,0x54853803,0x030787b3,0x00e787b3,0x00679793,0x55053803,0x010787b3,0x00a787b3,0x06f13023,0x1c800893,0x03170733,0x54053803,0x01070733,0x00a70733,0x06e13423,0x0007b803,0x00187813,0x04813883,0x01181663,0x16088863,0x0a80006f,0x03113c23,0x02013503,0x0b010593,0x03010613,0xe3cf50ef,0x14051c63,0x04813803,0x0a080463,0x1d013803,0xfff00293,0x06581663,0x06813703,0x00100893,0x01173023,0x00000893,0x01173423,0x08013803,0x01073823,0x0c813803,0x01073c23,0x00070793,0x02078793,0x03500813,0x0117b023,0x00878793,0xfff80813,0xfe081ae3,0x00070793,0x02078793,0x0d010713,0x08013803,0x00074883,0x01178023,0x00170713,0x00178793,0xfff80813,0xfe0816e3,0x06813703,0x13873783,0x00178793,0x12f73c23,0x06013783,0x0007b803,0xfe787813,0x05013883,0x01186833,0x00186813,0x0107b023,0x0a80006f,0x06013503,0x00053803,0x00287813,0x04080263,0x06813583,0x02813603,0x01013683,0x39868693,0x00000293,0x00000313,0x00000393,0x00000713,0x00000793,0x00000813,0x00000893,0x00000e13,0x00000e93,0x00000f13,0x00000f93,0xebcf60ef,0x06013503,0x06813583,0x00053703,0x00070793,0x0027d793,0x0017f793,0x1285b803,0x40f80833,0x1305b423,0xfe077713,0x00e53023,0x1385b783,0xfff78793,0x12f5bc23,0x0085b703,0x1205b883,0x01176733,0x01076733,0x00f76733,0x00071463,0x00e5b023,0x00000513,0x00813083,0x28010113,0x00008067]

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

def executableExtent : Nat := 940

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

def siteAt (index : Fin 235) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 235) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 235) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 235) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 235) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.RpcSub.RISCV64
