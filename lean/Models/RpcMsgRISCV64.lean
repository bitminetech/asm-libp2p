import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.RpcMsgTypes

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.RpcMsg.RISCV64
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
   ⟨96, .base 0x05013c23, .STORE (88,r 16,r 2,8), .STORE (88,r 16,r 2,8)⟩,
   ⟨100, .base 0x07013c23, .STORE (120,r 16,r 2,8), .STORE (120,r 16,r 2,8)⟩,
   ⟨104, .base 0x09013023, .STORE (128,r 16,r 2,8), .STORE (128,r 16,r 2,8)⟩,
   ⟨108, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨112, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨116, .base 0x00e50533, .RTYPE (r 14,r 10,r 10,.ADD), .RTYPE (r 14,r 10,r 10,.ADD)⟩,
   ⟨120, .base 0xff857513, .ITYPE (4088,r 10,r 10,.ANDI), .ITYPE (4088,r 10,r 10,.ANDI)⟩,
   ⟨124, .base 0x00777713, .ITYPE (7,r 14,r 14,.ANDI), .ITYPE (7,r 14,r 14,.ANDI)⟩,
   ⟨128, .base 0x08e13823, .STORE (144,r 14,r 2,8), .STORE (144,r 14,r 2,8)⟩,
   ⟨132, .base 0x04013783, .LOAD (64,r 2,r 15,false,8), .LOAD (64,r 2,r 15,false,8)⟩,
   ⟨136, .base 0x08f13c23, .STORE (152,r 15,r 2,8), .STORE (152,r 15,r 2,8)⟩,
   ⟨140, .base 0x09010593, .ITYPE (144,r 2,r 11,.ADDI), .ITYPE (144,r 2,r 11,.ADDI)⟩,
   ⟨144, .base 0xd61ff0ef, .JAL (2096480,r 1), .JAL (2096480,r 1)⟩,
   ⟨148, .base 0x09013703, .LOAD (144,r 2,r 14,false,8), .LOAD (144,r 2,r 14,false,8)⟩,
   ⟨152, .base 0x08070863, .BTYPE (144,r 0,r 14,.BEQ), .BTYPE (144,r 0,r 14,.BEQ)⟩,
   ⟨156, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨160, .base 0x34571063, .BTYPE (832,r 5,r 14,.BNE), .BTYPE (832,r 5,r 14,.BNE)⟩,
   ⟨164, .base 0x03813703, .LOAD (56,r 2,r 14,false,8), .LOAD (56,r 2,r 14,false,8)⟩,
   ⟨168, .base 0x04013783, .LOAD (64,r 2,r 15,false,8), .LOAD (64,r 2,r 15,false,8)⟩,
   ⟨172, .base 0x0b813803, .LOAD (184,r 2,r 16,false,8), .LOAD (184,r 2,r 16,false,8)⟩,
   ⟨176, .base 0x410787b3, .RTYPE (r 16,r 15,r 15,.SUB), .RTYPE (r 16,r 15,r 15,.SUB)⟩,
   ⟨180, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨184, .base 0x00e80833, .RTYPE (r 14,r 16,r 16,.ADD), .RTYPE (r 14,r 16,r 16,.ADD)⟩,
   ⟨188, .base 0x03013c23, .STORE (56,r 16,r 2,8), .STORE (56,r 16,r 2,8)⟩,
   ⟨192, .base 0x09813783, .LOAD (152,r 2,r 15,false,8), .LOAD (152,r 2,r 15,false,8)⟩,
   ⟨196, .base 0x0a013803, .LOAD (160,r 2,r 16,false,8), .LOAD (160,r 2,r 16,false,8)⟩,
   ⟨200, .base 0x0a813883, .LOAD (168,r 2,r 17,false,8), .LOAD (168,r 2,r 17,false,8)⟩,
   ⟨204, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨208, .base 0x02579063, .BTYPE (32,r 5,r 15,.BNE), .BTYPE (32,r 5,r 15,.BNE)⟩,
   ⟨212, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨216, .base 0xf8581ae3, .BTYPE (8084,r 5,r 16,.BNE), .BTYPE (8084,r 5,r 16,.BNE)⟩,
   ⟨220, .base 0x01170733, .RTYPE (r 17,r 14,r 14,.ADD), .RTYPE (r 17,r 14,r 14,.ADD)⟩,
   ⟨224, .base 0x06e13c23, .STORE (120,r 14,r 2,8), .STORE (120,r 14,r 2,8)⟩,
   ⟨228, .base 0x0b013883, .LOAD (176,r 2,r 17,false,8), .LOAD (176,r 2,r 17,false,8)⟩,
   ⟨232, .base 0x09113023, .STORE (128,r 17,r 2,8), .STORE (128,r 17,r 2,8)⟩,
   ⟨236, .base 0xf81ff06f, .JAL (2097024,r 0), .JAL (2097024,r 0)⟩,
   ⟨240, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨244, .base 0x02579063, .BTYPE (32,r 5,r 15,.BNE), .BTYPE (32,r 5,r 15,.BNE)⟩,
   ⟨248, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨252, .base 0xf65818e3, .BTYPE (8048,r 5,r 16,.BNE), .BTYPE (8048,r 5,r 16,.BNE)⟩,
   ⟨256, .base 0x01170733, .RTYPE (r 17,r 14,r 14,.ADD), .RTYPE (r 17,r 14,r 14,.ADD)⟩,
   ⟨260, .base 0x04e13423, .STORE (72,r 14,r 2,8), .STORE (72,r 14,r 2,8)⟩,
   ⟨264, .base 0x0b013883, .LOAD (176,r 2,r 17,false,8), .LOAD (176,r 2,r 17,false,8)⟩,
   ⟨268, .base 0x05113823, .STORE (80,r 17,r 2,8), .STORE (80,r 17,r 2,8)⟩,
   ⟨272, .base 0xf5dff06f, .JAL (2096988,r 0), .JAL (2096988,r 0)⟩,
   ⟨276, .base 0x00700293, .ITYPE (7,r 0,r 5,.ADDI), .ITYPE (7,r 0,r 5,.ADDI)⟩,
   ⟨280, .base 0xf457fae3, .BTYPE (8020,r 5,r 15,.BGEU), .BTYPE (8020,r 5,r 15,.BGEU)⟩,
   ⟨284, .base 0x00100893, .ITYPE (1,r 0,r 17,.ADDI), .ITYPE (1,r 0,r 17,.ADDI)⟩,
   ⟨288, .base 0x05113c23, .STORE (88,r 17,r 2,8), .STORE (88,r 17,r 2,8)⟩,
   ⟨292, .base 0xf49ff06f, .JAL (2096968,r 0), .JAL (2096968,r 0)⟩,
   ⟨296, .base 0x08013803, .LOAD (128,r 2,r 16,false,8), .LOAD (128,r 2,r 16,false,8)⟩,
   ⟨300, .base 0x2a080a63, .BTYPE (692,r 0,r 16,.BEQ), .BTYPE (692,r 0,r 16,.BEQ)⟩,
   ⟨304, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨308, .base 0x2a587663, .BTYPE (684,r 5,r 16,.BGEU), .BTYPE (684,r 5,r 16,.BGEU)⟩,
   ⟨312, .base 0x01013703, .LOAD (16,r 2,r 14,false,8), .LOAD (16,r 2,r 14,false,8)⟩,
   ⟨316, .base 0x07813783, .LOAD (120,r 2,r 15,false,8), .LOAD (120,r 2,r 15,false,8)⟩,
   ⟨320, .base 0x00f70733, .RTYPE (r 15,r 14,r 14,.ADD), .RTYPE (r 15,r 14,r 14,.ADD)⟩,
   ⟨324, .base 0x0d010793, .ITYPE (208,r 2,r 15,.ADDI), .ITYPE (208,r 2,r 15,.ADDI)⟩,
   ⟨328, .base 0x0d013023, .STORE (192,r 16,r 2,8), .STORE (192,r 16,r 2,8)⟩,
   ⟨332, .base 0x00074883, .LOAD (0,r 14,r 17,true,1), .LOAD (0,r 14,r 17,true,1)⟩,
   ⟨336, .base 0x01178023, .STORE (0,r 17,r 15,1), .STORE (0,r 17,r 15,1)⟩,
   ⟨340, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨344, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨348, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨352, .base 0xfe0816e3, .BTYPE (8172,r 0,r 16,.BNE), .BTYPE (8172,r 0,r 16,.BNE)⟩,
   ⟨356, .base 0x0d010513, .ITYPE (208,r 2,r 10,.ADDI), .ITYPE (208,r 2,r 10,.ADDI)⟩,
   ⟨360, .base 0x0c010593, .ITYPE (192,r 2,r 11,.ADDI), .ITYPE (192,r 2,r 11,.ADDI)⟩,
   ⟨364, .base 0x0c810613, .ITYPE (200,r 2,r 12,.ADDI), .ITYPE (200,r 2,r 12,.ADDI)⟩,
   ⟨368, .base 0xd70f00ef, .JAL (2033008,r 1), .JAL (2033008,r 1)⟩,
   ⟨372, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨376, .base 0x0c010593, .ITYPE (192,r 2,r 11,.ADDI), .ITYPE (192,r 2,r 11,.ADDI)⟩,
   ⟨380, .base 0x1d010613, .ITYPE (464,r 2,r 12,.ADDI), .ITYPE (464,r 2,r 12,.ADDI)⟩,
   ⟨384, .base 0xe61f80ef, .JAL (2068064,r 1), .JAL (2068064,r 1)⟩,
   ⟨388, .base 0x1d013703, .LOAD (464,r 2,r 14,false,8), .LOAD (464,r 2,r 14,false,8)⟩,
   ⟨392, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨396, .base 0x24570a63, .BTYPE (596,r 5,r 14,.BEQ), .BTYPE (596,r 5,r 14,.BEQ)⟩,
   ⟨400, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨404, .base 0x54053803, .LOAD (1344,r 10,r 16,false,8), .LOAD (1344,r 10,r 16,false,8)⟩,
   ⟨408, .base 0x00a80833, .RTYPE (r 10,r 16,r 16,.ADD), .RTYPE (r 10,r 16,r 16,.ADD)⟩,
   ⟨412, .base 0x1c800893, .ITYPE (456,r 0,r 17,.ADDI), .ITYPE (456,r 0,r 17,.ADDI)⟩,
   ⟨416, .base 0x03170733, .MUL (r 17,r 14,r 14,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 14,r 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨420, .base 0x00e80833, .RTYPE (r 14,r 16,r 16,.ADD), .RTYPE (r 14,r 16,r 16,.ADD)⟩,
   ⟨424, .base 0x00883883, .LOAD (8,r 16,r 17,false,8), .LOAD (8,r 16,r 17,false,8)⟩,
   ⟨428, .base 0x0018f893, .ITYPE (1,r 17,r 17,.ANDI), .ITYPE (1,r 17,r 17,.ANDI)⟩,
   ⟨432, .base 0x22088863, .BTYPE (560,r 0,r 17,.BEQ), .BTYPE (560,r 0,r 17,.BEQ)⟩,
   ⟨436, .base 0x05813703, .LOAD (88,r 2,r 14,false,8), .LOAD (88,r 2,r 14,false,8)⟩,
   ⟨440, .base 0x00071863, .BTYPE (16,r 0,r 14,.BNE), .BTYPE (16,r 0,r 14,.BNE)⟩,
   ⟨444, .base 0x05013703, .LOAD (80,r 2,r 14,false,8), .LOAD (80,r 2,r 14,false,8)⟩,
   ⟨448, .base 0x2b853783, .LOAD (696,r 10,r 15,false,8), .LOAD (696,r 10,r 15,false,8)⟩,
   ⟨452, .base 0x06e7f063, .BTYPE (96,r 14,r 15,.BGEU), .BTYPE (96,r 14,r 15,.BGEU)⟩,
   ⟨456, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨460, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨464, .base 0x06e13023, .STORE (96,r 14,r 2,8), .STORE (96,r 14,r 2,8)⟩,
   ⟨468, .base 0x1d013703, .LOAD (464,r 2,r 14,false,8), .LOAD (464,r 2,r 14,false,8)⟩,
   ⟨472, .base 0x06e13423, .STORE (104,r 14,r 2,8), .STORE (104,r 14,r 2,8)⟩,
   ⟨476, .base 0x00100713, .ITYPE (1,r 0,r 14,.ADDI), .ITYPE (1,r 0,r 14,.ADDI)⟩,
   ⟨480, .base 0x06e13823, .STORE (112,r 14,r 2,8), .STORE (112,r 14,r 2,8)⟩,
   ⟨484, .base 0x06010593, .ITYPE (96,r 2,r 11,.ADDI), .ITYPE (96,r 2,r 11,.ADDI)⟩,
   ⟨488, .base 0x00000293, .ITYPE (0,r 0,r 5,.ADDI), .ITYPE (0,r 0,r 5,.ADDI)⟩,
   ⟨492, .base 0x00000313, .ITYPE (0,r 0,r 6,.ADDI), .ITYPE (0,r 0,r 6,.ADDI)⟩,
   ⟨496, .base 0x00000393, .ITYPE (0,r 0,r 7,.ADDI), .ITYPE (0,r 0,r 7,.ADDI)⟩,
   ⟨500, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨504, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨508, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨512, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨516, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨520, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨524, .base 0x00000e13, .ITYPE (0,r 0,r 28,.ADDI), .ITYPE (0,r 0,r 28,.ADDI)⟩,
   ⟨528, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨532, .base 0x00000f13, .ITYPE (0,r 0,r 30,.ADDI), .ITYPE (0,r 0,r 30,.ADDI)⟩,
   ⟨536, .base 0x00000f93, .ITYPE (0,r 0,r 31,.ADDI), .ITYPE (0,r 0,r 31,.ADDI)⟩,
   ⟨540, .base 0x074010ef, .JAL (4212,r 1), .JAL (4212,r 1)⟩,
   ⟨544, .base 0x1c00006f, .JAL (448,r 0), .JAL (448,r 0)⟩,
   ⟨548, .base 0x59053783, .LOAD (1424,r 10,r 15,false,8), .LOAD (1424,r 10,r 15,false,8)⟩,
   ⟨552, .base 0x00a787b3, .RTYPE (r 10,r 15,r 15,.ADD), .RTYPE (r 10,r 15,r 15,.ADD)⟩,
   ⟨556, .base 0x59853803, .LOAD (1432,r 10,r 16,false,8), .LOAD (1432,r 10,r 16,false,8)⟩,
   ⟨560, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨564, .base 0x1a080663, .BTYPE (428,r 0,r 16,.BEQ), .BTYPE (428,r 0,r 16,.BEQ)⟩,
   ⟨568, .base 0x0007b883, .LOAD (0,r 15,r 17,false,8), .LOAD (0,r 15,r 17,false,8)⟩,
   ⟨572, .base 0x00088693, .ITYPE (0,r 17,r 13,.ADDI), .ITYPE (0,r 17,r 13,.ADDI)⟩,
   ⟨576, .base 0x0206d693, .SHIFTIOP (32,r 13,r 13,.SRLI), .SHIFTIOP (32,r 13,r 13,.SRLI)⟩,
   ⟨580, .base 0x00068a63, .BTYPE (20,r 0,r 13,.BEQ), .BTYPE (20,r 0,r 13,.BEQ)⟩,
   ⟨584, .base 0x06078793, .ITYPE (96,r 15,r 15,.ADDI), .ITYPE (96,r 15,r 15,.ADDI)⟩,
   ⟨588, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨592, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨596, .base 0xfe1ff06f, .JAL (2097120,r 0), .JAL (2097120,r 0)⟩,
   ⟨600, .base 0x06f13023, .STORE (96,r 15,r 2,8), .STORE (96,r 15,r 2,8)⟩,
   ⟨604, .base 0x00188893, .ITYPE (1,r 17,r 17,.ADDI), .ITYPE (1,r 17,r 17,.ADDI)⟩,
   ⟨608, .base 0x02089893, .SHIFTIOP (32,r 17,r 17,.SLLI), .SHIFTIOP (32,r 17,r 17,.SLLI)⟩,
   ⟨612, .base 0x00e8e8b3, .RTYPE (r 14,r 17,r 17,.OR), .RTYPE (r 14,r 17,r 17,.OR)⟩,
   ⟨616, .base 0x07113423, .STORE (104,r 17,r 2,8), .STORE (104,r 17,r 2,8)⟩,
   ⟨620, .base 0x02013583, .LOAD (32,r 2,r 11,false,8), .LOAD (32,r 2,r 11,false,8)⟩,
   ⟨624, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨628, .base 0x0085b783, .LOAD (8,r 11,r 15,false,8), .LOAD (8,r 11,r 15,false,8)⟩,
   ⟨632, .base 0x0105b803, .LOAD (16,r 11,r 16,false,8), .LOAD (16,r 11,r 16,false,8)⟩,
   ⟨636, .base 0x010787b3, .RTYPE (r 16,r 15,r 15,.ADD), .RTYPE (r 16,r 15,r 15,.ADD)⟩,
   ⟨640, .base 0x40f70733, .RTYPE (r 15,r 14,r 14,.SUB), .RTYPE (r 15,r 14,r 14,.SUB)⟩,
   ⟨644, .base 0x08013883, .LOAD (128,r 2,r 17,false,8), .LOAD (128,r 2,r 17,false,8)⟩,
   ⟨648, .base 0x03f88893, .ITYPE (63,r 17,r 17,.ADDI), .ITYPE (63,r 17,r 17,.ADDI)⟩,
   ⟨652, .base 0xff88f893, .ITYPE (4088,r 17,r 17,.ANDI), .ITYPE (4088,r 17,r 17,.ANDI)⟩,
   ⟨656, .base 0x00100513, .ITYPE (1,r 0,r 10,.ADDI), .ITYPE (1,r 0,r 10,.ADDI)⟩,
   ⟨660, .base 0x01177463, .BTYPE (8,r 17,r 14,.BGEU), .BTYPE (8,r 17,r 14,.BGEU)⟩,
   ⟨664, .base 0x14c0006f, .JAL (332,r 0), .JAL (332,r 0)⟩,
   ⟨668, .base 0x00b787b3, .RTYPE (r 11,r 15,r 15,.ADD), .RTYPE (r 11,r 15,r 15,.ADD)⟩,
   ⟨672, .base 0x1ef13023, .STORE (480,r 15,r 2,8), .STORE (480,r 15,r 2,8)⟩,
   ⟨676, .base 0x1f113423, .STORE (488,r 17,r 2,8), .STORE (488,r 17,r 2,8)⟩,
   ⟨680, .base 0x01180833, .RTYPE (r 17,r 16,r 16,.ADD), .RTYPE (r 17,r 16,r 16,.ADD)⟩,
   ⟨684, .base 0x1f013823, .STORE (496,r 16,r 2,8), .STORE (496,r 16,r 2,8)⟩,
   ⟨688, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨692, .base 0x05010593, .ITYPE (80,r 2,r 11,.ADDI), .ITYPE (80,r 2,r 11,.ADDI)⟩,
   ⟨696, .base 0x1d810613, .ITYPE (472,r 2,r 12,.ADDI), .ITYPE (472,r 2,r 12,.ADDI)⟩,
   ⟨700, .base 0x734020ef, .JAL (10036,r 1), .JAL (10036,r 1)⟩,
   ⟨704, .base 0x1d813783, .LOAD (472,r 2,r 15,false,8), .LOAD (472,r 2,r 15,false,8)⟩,
   ⟨708, .base 0x10078e63, .BTYPE (284,r 0,r 15,.BEQ), .BTYPE (284,r 0,r 15,.BEQ)⟩,
   ⟨712, .base 0x01013703, .LOAD (16,r 2,r 14,false,8), .LOAD (16,r 2,r 14,false,8)⟩,
   ⟨716, .base 0x00e787b3, .RTYPE (r 14,r 15,r 15,.ADD), .RTYPE (r 14,r 15,r 15,.ADD)⟩,
   ⟨720, .base 0x05013803, .LOAD (80,r 2,r 16,false,8), .LOAD (80,r 2,r 16,false,8)⟩,
   ⟨724, .base 0x02080263, .BTYPE (36,r 0,r 16,.BEQ), .BTYPE (36,r 0,r 16,.BEQ)⟩,
   ⟨728, .base 0x04813883, .LOAD (72,r 2,r 17,false,8), .LOAD (72,r 2,r 17,false,8)⟩,
   ⟨732, .base 0x01170733, .RTYPE (r 17,r 14,r 14,.ADD), .RTYPE (r 17,r 14,r 14,.ADD)⟩,
   ⟨736, .base 0x00074883, .LOAD (0,r 14,r 17,true,1), .LOAD (0,r 14,r 17,true,1)⟩,
   ⟨740, .base 0x01178023, .STORE (0,r 17,r 15,1), .STORE (0,r 17,r 15,1)⟩,
   ⟨744, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨748, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨752, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨756, .base 0xfe0816e3, .BTYPE (8172,r 0,r 16,.BNE), .BTYPE (8172,r 0,r 16,.BNE)⟩,
   ⟨760, .base 0x06013703, .LOAD (96,r 2,r 14,false,8), .LOAD (96,r 2,r 14,false,8)⟩,
   ⟨764, .base 0x06813783, .LOAD (104,r 2,r 15,false,8), .LOAD (104,r 2,r 15,false,8)⟩,
   ⟨768, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨772, .base 0x00100813, .ITYPE (1,r 0,r 16,.ADDI), .ITYPE (1,r 0,r 16,.ADDI)⟩,
   ⟨776, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨780, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨784, .base 0x00f73023, .STORE (0,r 15,r 14,8), .STORE (0,r 15,r 14,8)⟩,
   ⟨788, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨792, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨796, .base 0x00f73423, .STORE (8,r 15,r 14,8), .STORE (8,r 15,r 14,8)⟩,
   ⟨800, .base 0x1d013783, .LOAD (464,r 2,r 15,false,8), .LOAD (464,r 2,r 15,false,8)⟩,
   ⟨804, .base 0x00f73823, .STORE (16,r 15,r 14,8), .STORE (16,r 15,r 14,8)⟩,
   ⟨808, .base 0x1d813783, .LOAD (472,r 2,r 15,false,8), .LOAD (472,r 2,r 15,false,8)⟩,
   ⟨812, .base 0x00f73c23, .STORE (24,r 15,r 14,8), .STORE (24,r 15,r 14,8)⟩,
   ⟨816, .base 0x05013783, .LOAD (80,r 2,r 15,false,8), .LOAD (80,r 2,r 15,false,8)⟩,
   ⟨820, .base 0x02f73023, .STORE (32,r 15,r 14,8), .STORE (32,r 15,r 14,8)⟩,
   ⟨824, .base 0x02813583, .LOAD (40,r 2,r 11,false,8), .LOAD (40,r 2,r 11,false,8)⟩,
   ⟨828, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨832, .base 0x02f73423, .STORE (40,r 15,r 14,8), .STORE (40,r 15,r 14,8)⟩,
   ⟨836, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨840, .base 0x02f73823, .STORE (48,r 15,r 14,8), .STORE (48,r 15,r 14,8)⟩,
   ⟨844, .base 0x02f73c23, .STORE (56,r 15,r 14,8), .STORE (56,r 15,r 14,8)⟩,
   ⟨848, .base 0x04f73023, .STORE (64,r 15,r 14,8), .STORE (64,r 15,r 14,8)⟩,
   ⟨852, .base 0x04f73423, .STORE (72,r 15,r 14,8), .STORE (72,r 15,r 14,8)⟩,
   ⟨856, .base 0x04f73823, .STORE (80,r 15,r 14,8), .STORE (80,r 15,r 14,8)⟩,
   ⟨860, .base 0x04f73c23, .STORE (88,r 15,r 14,8), .STORE (88,r 15,r 14,8)⟩,
   ⟨864, .base 0x02013583, .LOAD (32,r 2,r 11,false,8), .LOAD (32,r 2,r 11,false,8)⟩,
   ⟨868, .base 0x1f013783, .LOAD (496,r 2,r 15,false,8), .LOAD (496,r 2,r 15,false,8)⟩,
   ⟨872, .base 0x00f5b823, .STORE (16,r 15,r 11,8), .STORE (16,r 15,r 11,8)⟩,
   ⟨876, .base 0x1e013703, .LOAD (480,r 2,r 14,false,8), .LOAD (480,r 2,r 14,false,8)⟩,
   ⟨880, .base 0x1e813803, .LOAD (488,r 2,r 16,false,8), .LOAD (488,r 2,r 16,false,8)⟩,
   ⟨884, .base 0x01073023, .STORE (0,r 16,r 14,8), .STORE (0,r 16,r 14,8)⟩,
   ⟨888, .base 0x01000793, .ITYPE (16,r 0,r 15,.ADDI), .ITYPE (16,r 0,r 15,.ADDI)⟩,
   ⟨892, .base 0x00f73423, .STORE (8,r 15,r 14,8), .STORE (8,r 15,r 14,8)⟩,
   ⟨896, .base 0x06813783, .LOAD (104,r 2,r 15,false,8), .LOAD (104,r 2,r 15,false,8)⟩,
   ⟨900, .base 0x00f73823, .STORE (16,r 15,r 14,8), .STORE (16,r 15,r 14,8)⟩,
   ⟨904, .base 0x03013783, .LOAD (48,r 2,r 15,false,8), .LOAD (48,r 2,r 15,false,8)⟩,
   ⟨908, .base 0x00f73c23, .STORE (24,r 15,r 14,8), .STORE (24,r 15,r 14,8)⟩,
   ⟨912, .base 0x1d813783, .LOAD (472,r 2,r 15,false,8), .LOAD (472,r 2,r 15,false,8)⟩,
   ⟨916, .base 0x02f73023, .STORE (32,r 15,r 14,8), .STORE (32,r 15,r 14,8)⟩,
   ⟨920, .base 0x05013783, .LOAD (80,r 2,r 15,false,8), .LOAD (80,r 2,r 15,false,8)⟩,
   ⟨924, .base 0x02f73423, .STORE (40,r 15,r 14,8), .STORE (40,r 15,r 14,8)⟩,
   ⟨928, .base 0x08013783, .LOAD (128,r 2,r 15,false,8), .LOAD (128,r 2,r 15,false,8)⟩,
   ⟨932, .base 0x02f73823, .STORE (48,r 15,r 14,8), .STORE (48,r 15,r 14,8)⟩,
   ⟨936, .base 0x00e80833, .RTYPE (r 14,r 16,r 16,.ADD), .RTYPE (r 14,r 16,r 16,.ADD)⟩,
   ⟨940, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨944, .base 0xff880813, .ITYPE (4088,r 16,r 16,.ADDI), .ITYPE (4088,r 16,r 16,.ADDI)⟩,
   ⟨948, .base 0x00f83023, .STORE (0,r 15,r 16,8), .STORE (0,r 15,r 16,8)⟩,
   ⟨952, .base 0x00070793, .ITYPE (0,r 14,r 15,.ADDI), .ITYPE (0,r 14,r 15,.ADDI)⟩,
   ⟨956, .base 0x03878793, .ITYPE (56,r 15,r 15,.ADDI), .ITYPE (56,r 15,r 15,.ADDI)⟩,
   ⟨960, .base 0x0d010713, .ITYPE (208,r 2,r 14,.ADDI), .ITYPE (208,r 2,r 14,.ADDI)⟩,
   ⟨964, .base 0x08013803, .LOAD (128,r 2,r 16,false,8), .LOAD (128,r 2,r 16,false,8)⟩,
   ⟨968, .base 0x00074883, .LOAD (0,r 14,r 17,true,1), .LOAD (0,r 14,r 17,true,1)⟩,
   ⟨972, .base 0x01178023, .STORE (0,r 17,r 15,1), .STORE (0,r 17,r 15,1)⟩,
   ⟨976, .base 0x00170713, .ITYPE (1,r 14,r 14,.ADDI), .ITYPE (1,r 14,r 14,.ADDI)⟩,
   ⟨980, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨984, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨988, .base 0xfe0816e3, .BTYPE (8172,r 0,r 16,.BNE), .BTYPE (8172,r 0,r 16,.BNE)⟩,
   ⟨992, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨996, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨1000, .base 0x28010113, .ITYPE (640,r 2,r 2,.ADDI), .ITYPE (640,r 2,r 2,.ADDI)⟩,
   ⟨1004, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xd8010113,0x00113423,0x00a13823,0x00b13c23,0x02c13023,0x02d13423,0x0005b783,0x53053703,0x00a70733,0x00078813,0x0b800893,0x03180833,0x01070733,0x00073803,0x02081813,0x00f86833,0x03013823,0x0085b703,0x02e13c23,0x0105b783,0x04f13023,0x00000813,0x05013423,0x05013823,0x05013c23,0x07013c23,0x09013023,0x01013503,0x03813703,0x00e50533,0xff857513,0x00777713,0x08e13823,0x04013783,0x08f13c23,0x09010593,0xd61ff0ef,0x09013703,0x08070863,0x00100293,0x34571063,0x03813703,0x04013783,0x0b813803,0x410787b3,0x04f13023,0x00e80833,0x03013c23,0x09813783,0x0a013803,0x0a813883,0x00400293,0x02579063,0x00200293,0xf8581ae3,0x01170733,0x06e13c23,0x0b013883,0x09113023,0xf81ff06f,0x00200293,0x02579063,0x00200293,0xf65818e3,0x01170733,0x04e13423,0x0b013883,0x05113823,0xf5dff06f,0x00700293,0xf457fae3,0x00100893,0x05113c23,0xf49ff06f,0x08013803,0x2a080a63,0x10100293,0x2a587663,0x01013703,0x07813783,0x00f70733,0x0d010793,0x0d013023,0x00074883,0x01178023,0x00170713,0x00178793,0xfff80813,0xfe0816e3,0x0d010513,0x0c010593,0x0c810613,0xd70f00ef,0x01013503,0x0c010593,0x1d010613,0xe61f80ef,0x1d013703,0xfff00293,0x24570a63,0x01013503,0x54053803,0x00a80833,0x1c800893,0x03170733,0x00e80833,0x00883883,0x0018f893,0x22088863,0x05813703,0x00071863,0x05013703,0x2b853783,0x06e7f063,0x01813583,0x0005b703,0x06e13023,0x1d013703,0x06e13423,0x00100713,0x06e13823,0x06010593,0x00000293,0x00000313,0x00000393,0x00000613,0x00000693,0x00000713,0x00000793,0x00000813,0x00000893,0x00000e13,0x00000e93,0x00000f13,0x00000f93,0x074010ef,0x1c00006f,0x59053783,0x00a787b3,0x59853803,0x00000713,0x1a080663,0x0007b883,0x00088693,0x0206d693,0x00068a63,0x06078793,0x00170713,0xfff80813,0xfe1ff06f,0x06f13023,0x00188893,0x02089893,0x00e8e8b3,0x07113423,0x02013583,0x0005b703,0x0085b783,0x0105b803,0x010787b3,0x40f70733,0x08013883,0x03f88893,0xff88f893,0x00100513,0x01177463,0x14c0006f,0x00b787b3,0x1ef13023,0x1f113423,0x01180833,0x1f013823,0x01013503,0x05010593,0x1d810613,0x734020ef,0x1d813783,0x10078e63,0x01013703,0x00e787b3,0x05013803,0x02080263,0x04813883,0x01170733,0x00074883,0x01178023,0x00170713,0x00178793,0xfff80813,0xfe0816e3,0x06013703,0x06813783,0x0207d793,0x00100813,0x02081813,0x0107e7b3,0x00f73023,0x01813583,0x0005b783,0x00f73423,0x1d013783,0x00f73823,0x1d813783,0x00f73c23,0x05013783,0x02f73023,0x02813583,0x0005b783,0x02f73423,0x00000793,0x02f73823,0x02f73c23,0x04f73023,0x04f73423,0x04f73823,0x04f73c23,0x02013583,0x1f013783,0x00f5b823,0x1e013703,0x1e813803,0x01073023,0x01000793,0x00f73423,0x06813783,0x00f73823,0x03013783,0x00f73c23,0x1d813783,0x02f73023,0x05013783,0x02f73423,0x08013783,0x02f73823,0x00e80833,0x00000793,0xff880813,0x00f83023,0x00070793,0x03878793,0x0d010713,0x08013803,0x00074883,0x01178023,0x00170713,0x00178793,0xfff80813,0xfe0816e3,0x00000513,0x00813083,0x28010113,0x00008067]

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

def executableExtent : Nat := 1008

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

def siteAt (index : Fin 252) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 252) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 252) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 252) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 252) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.RpcMsg.RISCV64
