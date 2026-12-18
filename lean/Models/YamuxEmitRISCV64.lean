import Requirements.YamuxHeaderRISCV64Equal
import Requirements.ChunkTakeRISCV64Equal
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract

noncomputable section

namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 30000

def sites : List Site :=
  [⟨0, .base 0xf5010113, .ITYPE (3920,r 2,r 2,.ADDI), .ITYPE (3920,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113023, .STORE (0,r 1,r 2,8), .STORE (0,r 1,r 2,8)⟩,
   ⟨8, .base 0x00813423, .STORE (8,r 8,r 2,8), .STORE (8,r 8,r 2,8)⟩,
   ⟨12, .base 0x00913823, .STORE (16,r 9,r 2,8), .STORE (16,r 9,r 2,8)⟩,
   ⟨16, .base 0x01213c23, .STORE (24,r 18,r 2,8), .STORE (24,r 18,r 2,8)⟩,
   ⟨20, .base 0x03313023, .STORE (32,r 19,r 2,8), .STORE (32,r 19,r 2,8)⟩,
   ⟨24, .base 0x03413423, .STORE (40,r 20,r 2,8), .STORE (40,r 20,r 2,8)⟩,
   ⟨28, .base 0x03513823, .STORE (48,r 21,r 2,8), .STORE (48,r 21,r 2,8)⟩,
   ⟨32, .base 0x03613c23, .STORE (56,r 22,r 2,8), .STORE (56,r 22,r 2,8)⟩,
   ⟨36, .base 0x05713023, .STORE (64,r 23,r 2,8), .STORE (64,r 23,r 2,8)⟩,
   ⟨40, .base 0x05813423, .STORE (72,r 24,r 2,8), .STORE (72,r 24,r 2,8)⟩,
   ⟨44, .base 0x05913823, .STORE (80,r 25,r 2,8), .STORE (80,r 25,r 2,8)⟩,
   ⟨48, .base 0x05a13c23, .STORE (88,r 26,r 2,8), .STORE (88,r 26,r 2,8)⟩,
   ⟨52, .base 0x07b13023, .STORE (96,r 27,r 2,8), .STORE (96,r 27,r 2,8)⟩,
   ⟨56, .base 0x00050c93, .ITYPE (0,r 10,r 25,.ADDI), .ITYPE (0,r 10,r 25,.ADDI)⟩,
   ⟨60, .base 0x00068d13, .ITYPE (0,r 13,r 26,.ADDI), .ITYPE (0,r 13,r 26,.ADDI)⟩,
   ⟨64, .base 0x0005b483, .LOAD (0,r 11,r 9,false,8), .LOAD (0,r 11,r 9,false,8)⟩,
   ⟨68, .base 0x0085b903, .LOAD (8,r 11,r 18,false,8), .LOAD (8,r 11,r 18,false,8)⟩,
   ⟨72, .base 0x0105bc03, .LOAD (16,r 11,r 24,false,8), .LOAD (16,r 11,r 24,false,8)⟩,
   ⟨76, .base 0x0185ba03, .LOAD (24,r 11,r 20,false,8), .LOAD (24,r 11,r 20,false,8)⟩,
   ⟨80, .base 0x009c84b3, .RTYPE (r 9,r 25,r 9,.ADD), .RTYPE (r 9,r 25,r 9,.ADD)⟩,
   ⟨84, .base 0x012c8933, .RTYPE (r 18,r 25,r 18,.ADD), .RTYPE (r 18,r 25,r 18,.ADD)⟩,
   ⟨88, .base 0x018609b3, .RTYPE (r 24,r 12,r 19,.ADD), .RTYPE (r 24,r 12,r 19,.ADD)⟩,
   ⟨92, .base 0x00098c13, .ITYPE (0,r 19,r 24,.ADDI), .ITYPE (0,r 19,r 24,.ADDI)⟩,
   ⟨96, .base 0x01498a33, .RTYPE (r 20,r 19,r 20,.ADD), .RTYPE (r 20,r 19,r 20,.ADD)⟩,
   ⟨100, .base 0x01893a83, .LOAD (24,r 18,r 21,false,8), .LOAD (24,r 18,r 21,false,8)⟩,
   ⟨104, .base 0x01093b03, .LOAD (16,r 18,r 22,false,8), .LOAD (16,r 18,r 22,false,8)⟩,
   ⟨108, .base 0x020af293, .ITYPE (32,r 21,r 5,.ANDI), .ITYPE (32,r 21,r 5,.ANDI)⟩,
   ⟨112, .base 0x0c028263, .BTYPE (196,r 0,r 5,.BEQ), .BTYPE (196,r 0,r 5,.BEQ)⟩,
   ⟨116, .base 0x413a02b3, .RTYPE (r 19,r 20,r 5,.SUB), .RTYPE (r 19,r 20,r 5,.SUB)⟩,
   ⟨120, .base 0x00c00313, .ITYPE (12,r 0,r 6,.ADDI), .ITYPE (12,r 0,r 6,.ADDI)⟩,
   ⟨124, .base 0x4662ee63, .BTYPE (1148,r 6,r 5,.BLTU), .BTYPE (1148,r 6,r 5,.BLTU)⟩,
   ⟨128, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
   ⟨132, .base 0x00100593, .ITYPE (1,r 0,r 11,.ADDI), .ITYPE (1,r 0,r 11,.ADDI)⟩,
   ⟨136, .base 0x00800613, .ITYPE (8,r 0,r 12,.ADDI), .ITYPE (8,r 0,r 12,.ADDI)⟩,
   ⟨140, .base 0x000b0693, .ITYPE (0,r 22,r 13,.ADDI), .ITYPE (0,r 22,r 13,.ADDI)⟩,
   ⟨144, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨148, .base 0x06b13823, .STORE (112,r 11,r 2,8), .STORE (112,r 11,r 2,8)⟩,
   ⟨152, .base 0x06c13c23, .STORE (120,r 12,r 2,8), .STORE (120,r 12,r 2,8)⟩,
   ⟨156, .base 0x08d13023, .STORE (128,r 13,r 2,8), .STORE (128,r 13,r 2,8)⟩,
   ⟨160, .base 0x08e13423, .STORE (136,r 14,r 2,8), .STORE (136,r 14,r 2,8)⟩,
   ⟨164, .base 0x0aa13023, .STORE (160,r 10,r 2,8), .STORE (160,r 10,r 2,8)⟩,
   ⟨168, .base 0x07010513, .ITYPE (112,r 2,r 10,.ADDI), .ITYPE (112,r 2,r 10,.ADDI)⟩,
   ⟨172, .base 0x07810593, .ITYPE (120,r 2,r 11,.ADDI), .ITYPE (120,r 2,r 11,.ADDI)⟩,
   ⟨176, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨180, .base 0x08810693, .ITYPE (136,r 2,r 13,.ADDI), .ITYPE (136,r 2,r 13,.ADDI)⟩,
   ⟨184, .base 0x09010713, .ITYPE (144,r 2,r 14,.ADDI), .ITYPE (144,r 2,r 14,.ADDI)⟩,
   ⟨188, .base 0xe15ff0ef, .JAL (2096660,r 1), .JAL (2096660,r 1)⟩,
   ⟨192, .base 0x0a013503, .LOAD (160,r 2,r 10,false,8), .LOAD (160,r 2,r 10,false,8)⟩,
   ⟨196, .base 0x09014283, .LOAD (144,r 2,r 5,true,1), .LOAD (144,r 2,r 5,true,1)⟩,
   ⟨200, .base 0x00550023, .STORE (0,r 5,r 10,1), .STORE (0,r 5,r 10,1)⟩,
   ⟨204, .base 0x09114283, .LOAD (145,r 2,r 5,true,1), .LOAD (145,r 2,r 5,true,1)⟩,
   ⟨208, .base 0x005500a3, .STORE (1,r 5,r 10,1), .STORE (1,r 5,r 10,1)⟩,
   ⟨212, .base 0x09214283, .LOAD (146,r 2,r 5,true,1), .LOAD (146,r 2,r 5,true,1)⟩,
   ⟨216, .base 0x00550123, .STORE (2,r 5,r 10,1), .STORE (2,r 5,r 10,1)⟩,
   ⟨220, .base 0x09314283, .LOAD (147,r 2,r 5,true,1), .LOAD (147,r 2,r 5,true,1)⟩,
   ⟨224, .base 0x005501a3, .STORE (3,r 5,r 10,1), .STORE (3,r 5,r 10,1)⟩,
   ⟨228, .base 0x09414283, .LOAD (148,r 2,r 5,true,1), .LOAD (148,r 2,r 5,true,1)⟩,
   ⟨232, .base 0x00550223, .STORE (4,r 5,r 10,1), .STORE (4,r 5,r 10,1)⟩,
   ⟨236, .base 0x09514283, .LOAD (149,r 2,r 5,true,1), .LOAD (149,r 2,r 5,true,1)⟩,
   ⟨240, .base 0x005502a3, .STORE (5,r 5,r 10,1), .STORE (5,r 5,r 10,1)⟩,
   ⟨244, .base 0x09614283, .LOAD (150,r 2,r 5,true,1), .LOAD (150,r 2,r 5,true,1)⟩,
   ⟨248, .base 0x00550323, .STORE (6,r 5,r 10,1), .STORE (6,r 5,r 10,1)⟩,
   ⟨252, .base 0x09714283, .LOAD (151,r 2,r 5,true,1), .LOAD (151,r 2,r 5,true,1)⟩,
   ⟨256, .base 0x005503a3, .STORE (7,r 5,r 10,1), .STORE (7,r 5,r 10,1)⟩,
   ⟨260, .base 0x09814283, .LOAD (152,r 2,r 5,true,1), .LOAD (152,r 2,r 5,true,1)⟩,
   ⟨264, .base 0x00550423, .STORE (8,r 5,r 10,1), .STORE (8,r 5,r 10,1)⟩,
   ⟨268, .base 0x09914283, .LOAD (153,r 2,r 5,true,1), .LOAD (153,r 2,r 5,true,1)⟩,
   ⟨272, .base 0x005504a3, .STORE (9,r 5,r 10,1), .STORE (9,r 5,r 10,1)⟩,
   ⟨276, .base 0x09a14283, .LOAD (154,r 2,r 5,true,1), .LOAD (154,r 2,r 5,true,1)⟩,
   ⟨280, .base 0x00550523, .STORE (10,r 5,r 10,1), .STORE (10,r 5,r 10,1)⟩,
   ⟨284, .base 0x09b14283, .LOAD (155,r 2,r 5,true,1), .LOAD (155,r 2,r 5,true,1)⟩,
   ⟨288, .base 0x005505a3, .STORE (11,r 5,r 10,1), .STORE (11,r 5,r 10,1)⟩,
   ⟨292, .base 0x00c50513, .ITYPE (12,r 10,r 10,.ADDI), .ITYPE (12,r 10,r 10,.ADDI)⟩,
   ⟨296, .base 0x00050993, .ITYPE (0,r 10,r 19,.ADDI), .ITYPE (0,r 10,r 19,.ADDI)⟩,
   ⟨300, .base 0x100aea93, .ITYPE (256,r 21,r 21,.ORI), .ITYPE (256,r 21,r 21,.ORI)⟩,
   ⟨304, .base 0x3c80006f, .JAL (968,r 0), .JAL (968,r 0)⟩,
   ⟨308, .base 0x006af293, .ITYPE (6,r 21,r 5,.ANDI), .ITYPE (6,r 21,r 5,.ANDI)⟩,
   ⟨312, .base 0x0e028263, .BTYPE (228,r 0,r 5,.BEQ), .BTYPE (228,r 0,r 5,.BEQ)⟩,
   ⟨316, .base 0x413a02b3, .RTYPE (r 19,r 20,r 5,.SUB), .RTYPE (r 19,r 20,r 5,.SUB)⟩,
   ⟨320, .base 0x00c00313, .ITYPE (12,r 0,r 6,.ADDI), .ITYPE (12,r 0,r 6,.ADDI)⟩,
   ⟨324, .base 0x3a62ea63, .BTYPE (948,r 6,r 5,.BLTU), .BTYPE (948,r 6,r 5,.BLTU)⟩,
   ⟨328, .base 0x002af613, .ITYPE (2,r 21,r 12,.ANDI), .ITYPE (2,r 21,r 12,.ANDI)⟩,
   ⟨332, .base 0x00165613, .SHIFTIOP (1,r 12,r 12,.SRLI), .SHIFTIOP (1,r 12,r 12,.SRLI)⟩,
   ⟨336, .base 0x004af293, .ITYPE (4,r 21,r 5,.ANDI), .ITYPE (4,r 21,r 5,.ANDI)⟩,
   ⟨340, .base 0x00028463, .BTYPE (8,r 0,r 5,.BEQ), .BTYPE (8,r 0,r 5,.BEQ)⟩,
   ⟨344, .base 0x00200613, .ITYPE (2,r 0,r 12,.ADDI), .ITYPE (2,r 0,r 12,.ADDI)⟩,
   ⟨348, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
   ⟨352, .base 0x00100593, .ITYPE (1,r 0,r 11,.ADDI), .ITYPE (1,r 0,r 11,.ADDI)⟩,
   ⟨356, .base 0x000b0693, .ITYPE (0,r 22,r 13,.ADDI), .ITYPE (0,r 22,r 13,.ADDI)⟩,
   ⟨360, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨364, .base 0x06b13823, .STORE (112,r 11,r 2,8), .STORE (112,r 11,r 2,8)⟩,
   ⟨368, .base 0x06c13c23, .STORE (120,r 12,r 2,8), .STORE (120,r 12,r 2,8)⟩,
   ⟨372, .base 0x08d13023, .STORE (128,r 13,r 2,8), .STORE (128,r 13,r 2,8)⟩,
   ⟨376, .base 0x08e13423, .STORE (136,r 14,r 2,8), .STORE (136,r 14,r 2,8)⟩,
   ⟨380, .base 0x0aa13023, .STORE (160,r 10,r 2,8), .STORE (160,r 10,r 2,8)⟩,
   ⟨384, .base 0x07010513, .ITYPE (112,r 2,r 10,.ADDI), .ITYPE (112,r 2,r 10,.ADDI)⟩,
   ⟨388, .base 0x07810593, .ITYPE (120,r 2,r 11,.ADDI), .ITYPE (120,r 2,r 11,.ADDI)⟩,
   ⟨392, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨396, .base 0x08810693, .ITYPE (136,r 2,r 13,.ADDI), .ITYPE (136,r 2,r 13,.ADDI)⟩,
   ⟨400, .base 0x09010713, .ITYPE (144,r 2,r 14,.ADDI), .ITYPE (144,r 2,r 14,.ADDI)⟩,
   ⟨404, .base 0xd3dff0ef, .JAL (2096444,r 1), .JAL (2096444,r 1)⟩,
   ⟨408, .base 0x0a013503, .LOAD (160,r 2,r 10,false,8), .LOAD (160,r 2,r 10,false,8)⟩,
   ⟨412, .base 0x09014283, .LOAD (144,r 2,r 5,true,1), .LOAD (144,r 2,r 5,true,1)⟩,
   ⟨416, .base 0x00550023, .STORE (0,r 5,r 10,1), .STORE (0,r 5,r 10,1)⟩,
   ⟨420, .base 0x09114283, .LOAD (145,r 2,r 5,true,1), .LOAD (145,r 2,r 5,true,1)⟩,
   ⟨424, .base 0x005500a3, .STORE (1,r 5,r 10,1), .STORE (1,r 5,r 10,1)⟩,
   ⟨428, .base 0x09214283, .LOAD (146,r 2,r 5,true,1), .LOAD (146,r 2,r 5,true,1)⟩,
   ⟨432, .base 0x00550123, .STORE (2,r 5,r 10,1), .STORE (2,r 5,r 10,1)⟩,
   ⟨436, .base 0x09314283, .LOAD (147,r 2,r 5,true,1), .LOAD (147,r 2,r 5,true,1)⟩,
   ⟨440, .base 0x005501a3, .STORE (3,r 5,r 10,1), .STORE (3,r 5,r 10,1)⟩,
   ⟨444, .base 0x09414283, .LOAD (148,r 2,r 5,true,1), .LOAD (148,r 2,r 5,true,1)⟩,
   ⟨448, .base 0x00550223, .STORE (4,r 5,r 10,1), .STORE (4,r 5,r 10,1)⟩,
   ⟨452, .base 0x09514283, .LOAD (149,r 2,r 5,true,1), .LOAD (149,r 2,r 5,true,1)⟩,
   ⟨456, .base 0x005502a3, .STORE (5,r 5,r 10,1), .STORE (5,r 5,r 10,1)⟩,
   ⟨460, .base 0x09614283, .LOAD (150,r 2,r 5,true,1), .LOAD (150,r 2,r 5,true,1)⟩,
   ⟨464, .base 0x00550323, .STORE (6,r 5,r 10,1), .STORE (6,r 5,r 10,1)⟩,
   ⟨468, .base 0x09714283, .LOAD (151,r 2,r 5,true,1), .LOAD (151,r 2,r 5,true,1)⟩,
   ⟨472, .base 0x005503a3, .STORE (7,r 5,r 10,1), .STORE (7,r 5,r 10,1)⟩,
   ⟨476, .base 0x09814283, .LOAD (152,r 2,r 5,true,1), .LOAD (152,r 2,r 5,true,1)⟩,
   ⟨480, .base 0x00550423, .STORE (8,r 5,r 10,1), .STORE (8,r 5,r 10,1)⟩,
   ⟨484, .base 0x09914283, .LOAD (153,r 2,r 5,true,1), .LOAD (153,r 2,r 5,true,1)⟩,
   ⟨488, .base 0x005504a3, .STORE (9,r 5,r 10,1), .STORE (9,r 5,r 10,1)⟩,
   ⟨492, .base 0x09a14283, .LOAD (154,r 2,r 5,true,1), .LOAD (154,r 2,r 5,true,1)⟩,
   ⟨496, .base 0x00550523, .STORE (10,r 5,r 10,1), .STORE (10,r 5,r 10,1)⟩,
   ⟨500, .base 0x09b14283, .LOAD (155,r 2,r 5,true,1), .LOAD (155,r 2,r 5,true,1)⟩,
   ⟨504, .base 0x005505a3, .STORE (11,r 5,r 10,1), .STORE (11,r 5,r 10,1)⟩,
   ⟨508, .base 0x00c50513, .ITYPE (12,r 10,r 10,.ADDI), .ITYPE (12,r 10,r 10,.ADDI)⟩,
   ⟨512, .base 0x00050993, .ITYPE (0,r 10,r 19,.ADDI), .ITYPE (0,r 10,r 19,.ADDI)⟩,
   ⟨516, .base 0x004af293, .ITYPE (4,r 21,r 5,.ANDI), .ITYPE (4,r 21,r 5,.ANDI)⟩,
   ⟨520, .base 0x00028863, .BTYPE (16,r 0,r 5,.BEQ), .BTYPE (16,r 0,r 5,.BEQ)⟩,
   ⟨524, .base 0x6004b283, .LOAD (1536,r 9,r 5,false,8), .LOAD (1536,r 9,r 5,false,8)⟩,
   ⟨528, .base 0xfff28293, .ITYPE (4095,r 5,r 5,.ADDI), .ITYPE (4095,r 5,r 5,.ADDI)⟩,
   ⟨532, .base 0x6054b023, .STORE (1536,r 5,r 9,8), .STORE (1536,r 5,r 9,8)⟩,
   ⟨536, .base 0xff9afa93, .ITYPE (4089,r 21,r 21,.ANDI), .ITYPE (4089,r 21,r 21,.ANDI)⟩,
   ⟨540, .base 0x05093283, .LOAD (80,r 18,r 5,false,8), .LOAD (80,r 18,r 5,false,8)⟩,
   ⟨544, .base 0x00010337, .UTYPE (16,r 6,.LUI), .UTYPE (16,r 6,.LUI)⟩,
   ⟨548, .base 0x0c62e863, .BTYPE (208,r 6,r 5,.BLTU), .BTYPE (208,r 6,r 5,.BLTU)⟩,
   ⟨552, .base 0x413a0333, .RTYPE (r 19,r 20,r 6,.SUB), .RTYPE (r 19,r 20,r 6,.SUB)⟩,
   ⟨556, .base 0x00c00393, .ITYPE (12,r 0,r 7,.ADDI), .ITYPE (12,r 0,r 7,.ADDI)⟩,
   ⟨560, .base 0x2c736463, .BTYPE (712,r 7,r 6,.BLTU), .BTYPE (712,r 7,r 6,.BLTU)⟩,
   ⟨564, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
   ⟨568, .base 0x00100593, .ITYPE (1,r 0,r 11,.ADDI), .ITYPE (1,r 0,r 11,.ADDI)⟩,
   ⟨572, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨576, .base 0x000b0693, .ITYPE (0,r 22,r 13,.ADDI), .ITYPE (0,r 22,r 13,.ADDI)⟩,
   ⟨580, .base 0x00028713, .ITYPE (0,r 5,r 14,.ADDI), .ITYPE (0,r 5,r 14,.ADDI)⟩,
   ⟨584, .base 0x06b13823, .STORE (112,r 11,r 2,8), .STORE (112,r 11,r 2,8)⟩,
   ⟨588, .base 0x06c13c23, .STORE (120,r 12,r 2,8), .STORE (120,r 12,r 2,8)⟩,
   ⟨592, .base 0x08d13023, .STORE (128,r 13,r 2,8), .STORE (128,r 13,r 2,8)⟩,
   ⟨596, .base 0x08e13423, .STORE (136,r 14,r 2,8), .STORE (136,r 14,r 2,8)⟩,
   ⟨600, .base 0x0aa13023, .STORE (160,r 10,r 2,8), .STORE (160,r 10,r 2,8)⟩,
   ⟨604, .base 0x07010513, .ITYPE (112,r 2,r 10,.ADDI), .ITYPE (112,r 2,r 10,.ADDI)⟩,
   ⟨608, .base 0x07810593, .ITYPE (120,r 2,r 11,.ADDI), .ITYPE (120,r 2,r 11,.ADDI)⟩,
   ⟨612, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨616, .base 0x08810693, .ITYPE (136,r 2,r 13,.ADDI), .ITYPE (136,r 2,r 13,.ADDI)⟩,
   ⟨620, .base 0x09010713, .ITYPE (144,r 2,r 14,.ADDI), .ITYPE (144,r 2,r 14,.ADDI)⟩,
   ⟨624, .base 0xc61ff0ef, .JAL (2096224,r 1), .JAL (2096224,r 1)⟩,
   ⟨628, .base 0x0a013503, .LOAD (160,r 2,r 10,false,8), .LOAD (160,r 2,r 10,false,8)⟩,
   ⟨632, .base 0x09014283, .LOAD (144,r 2,r 5,true,1), .LOAD (144,r 2,r 5,true,1)⟩,
   ⟨636, .base 0x00550023, .STORE (0,r 5,r 10,1), .STORE (0,r 5,r 10,1)⟩,
   ⟨640, .base 0x09114283, .LOAD (145,r 2,r 5,true,1), .LOAD (145,r 2,r 5,true,1)⟩,
   ⟨644, .base 0x005500a3, .STORE (1,r 5,r 10,1), .STORE (1,r 5,r 10,1)⟩,
   ⟨648, .base 0x09214283, .LOAD (146,r 2,r 5,true,1), .LOAD (146,r 2,r 5,true,1)⟩,
   ⟨652, .base 0x00550123, .STORE (2,r 5,r 10,1), .STORE (2,r 5,r 10,1)⟩,
   ⟨656, .base 0x09314283, .LOAD (147,r 2,r 5,true,1), .LOAD (147,r 2,r 5,true,1)⟩,
   ⟨660, .base 0x005501a3, .STORE (3,r 5,r 10,1), .STORE (3,r 5,r 10,1)⟩,
   ⟨664, .base 0x09414283, .LOAD (148,r 2,r 5,true,1), .LOAD (148,r 2,r 5,true,1)⟩,
   ⟨668, .base 0x00550223, .STORE (4,r 5,r 10,1), .STORE (4,r 5,r 10,1)⟩,
   ⟨672, .base 0x09514283, .LOAD (149,r 2,r 5,true,1), .LOAD (149,r 2,r 5,true,1)⟩,
   ⟨676, .base 0x005502a3, .STORE (5,r 5,r 10,1), .STORE (5,r 5,r 10,1)⟩,
   ⟨680, .base 0x09614283, .LOAD (150,r 2,r 5,true,1), .LOAD (150,r 2,r 5,true,1)⟩,
   ⟨684, .base 0x00550323, .STORE (6,r 5,r 10,1), .STORE (6,r 5,r 10,1)⟩,
   ⟨688, .base 0x09714283, .LOAD (151,r 2,r 5,true,1), .LOAD (151,r 2,r 5,true,1)⟩,
   ⟨692, .base 0x005503a3, .STORE (7,r 5,r 10,1), .STORE (7,r 5,r 10,1)⟩,
   ⟨696, .base 0x09814283, .LOAD (152,r 2,r 5,true,1), .LOAD (152,r 2,r 5,true,1)⟩,
   ⟨700, .base 0x00550423, .STORE (8,r 5,r 10,1), .STORE (8,r 5,r 10,1)⟩,
   ⟨704, .base 0x09914283, .LOAD (153,r 2,r 5,true,1), .LOAD (153,r 2,r 5,true,1)⟩,
   ⟨708, .base 0x005504a3, .STORE (9,r 5,r 10,1), .STORE (9,r 5,r 10,1)⟩,
   ⟨712, .base 0x09a14283, .LOAD (154,r 2,r 5,true,1), .LOAD (154,r 2,r 5,true,1)⟩,
   ⟨716, .base 0x00550523, .STORE (10,r 5,r 10,1), .STORE (10,r 5,r 10,1)⟩,
   ⟨720, .base 0x09b14283, .LOAD (155,r 2,r 5,true,1), .LOAD (155,r 2,r 5,true,1)⟩,
   ⟨724, .base 0x005505a3, .STORE (11,r 5,r 10,1), .STORE (11,r 5,r 10,1)⟩,
   ⟨728, .base 0x00c50513, .ITYPE (12,r 10,r 10,.ADDI), .ITYPE (12,r 10,r 10,.ADDI)⟩,
   ⟨732, .base 0x00050993, .ITYPE (0,r 10,r 19,.ADDI), .ITYPE (0,r 10,r 19,.ADDI)⟩,
   ⟨736, .base 0x05093283, .LOAD (80,r 18,r 5,false,8), .LOAD (80,r 18,r 5,false,8)⟩,
   ⟨740, .base 0x04893303, .LOAD (72,r 18,r 6,false,8), .LOAD (72,r 18,r 6,false,8)⟩,
   ⟨744, .base 0x00530333, .RTYPE (r 5,r 6,r 6,.ADD), .RTYPE (r 5,r 6,r 6,.ADD)⟩,
   ⟨748, .base 0x04693423, .STORE (72,r 6,r 18,8), .STORE (72,r 6,r 18,8)⟩,
   ⟨752, .base 0x04093823, .STORE (80,r 0,r 18,8), .STORE (80,r 0,r 18,8)⟩,
   ⟨756, .base 0x05893283, .LOAD (88,r 18,r 5,false,8), .LOAD (88,r 18,r 5,false,8)⟩,
   ⟨760, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨764, .base 0x12628063, .BTYPE (288,r 6,r 5,.BEQ), .BTYPE (288,r 6,r 5,.BEQ)⟩,
   ⟨768, .base 0x04093303, .LOAD (64,r 18,r 6,false,8), .LOAD (64,r 18,r 6,false,8)⟩,
   ⟨772, .base 0x1e030a63, .BTYPE (500,r 0,r 6,.BEQ), .BTYPE (500,r 0,r 6,.BEQ)⟩,
   ⟨776, .base 0x413a03b3, .RTYPE (r 19,r 20,r 7,.SUB), .RTYPE (r 19,r 20,r 7,.SUB)⟩,
   ⟨780, .base 0x00d00e13, .ITYPE (13,r 0,r 28,.ADDI), .ITYPE (13,r 0,r 28,.ADDI)⟩,
   ⟨784, .base 0x1fc3e463, .BTYPE (488,r 28,r 7,.BLTU), .BTYPE (488,r 28,r 7,.BLTU)⟩,
   ⟨788, .base 0xff438393, .ITYPE (4084,r 7,r 7,.ADDI), .ITYPE (4084,r 7,r 7,.ADDI)⟩,
   ⟨792, .base 0x00030613, .ITYPE (0,r 6,r 12,.ADDI), .ITYPE (0,r 6,r 12,.ADDI)⟩,
   ⟨796, .base 0x00736463, .BTYPE (8,r 7,r 6,.BLTU), .BTYPE (8,r 7,r 6,.BLTU)⟩,
   ⟨800, .base 0x00038613, .ITYPE (0,r 7,r 12,.ADDI), .ITYPE (0,r 7,r 12,.ADDI)⟩,
   ⟨804, .base 0x00090513, .ITYPE (0,r 18,r 10,.ADDI), .ITYPE (0,r 18,r 10,.ADDI)⟩,
   ⟨808, .base 0x00c98593, .ITYPE (12,r 19,r 11,.ADDI), .ITYPE (12,r 19,r 11,.ADDI)⟩,
   ⟨812, .base 0x05853283, .LOAD (88,r 10,r 5,false,8), .LOAD (88,r 10,r 5,false,8)⟩,
   ⟨816, .base 0x41950533, .RTYPE (r 25,r 10,r 10,.SUB), .RTYPE (r 25,r 10,r 10,.SUB)⟩,
   ⟨820, .base 0x0075f313, .ITYPE (7,r 11,r 6,.ANDI), .ITYPE (7,r 11,r 6,.ANDI)⟩,
   ⟨824, .base 0x06513823, .STORE (112,r 5,r 2,8), .STORE (112,r 5,r 2,8)⟩,
   ⟨828, .base 0x06c13c23, .STORE (120,r 12,r 2,8), .STORE (120,r 12,r 2,8)⟩,
   ⟨832, .base 0x08a13023, .STORE (128,r 10,r 2,8), .STORE (128,r 10,r 2,8)⟩,
   ⟨836, .base 0x08613423, .STORE (136,r 6,r 2,8), .STORE (136,r 6,r 2,8)⟩,
   ⟨840, .base 0xff85f613, .ITYPE (4088,r 11,r 12,.ANDI), .ITYPE (4088,r 11,r 12,.ANDI)⟩,
   ⟨844, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨848, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨852, .base 0xbfdff0ef, .JAL (2096124,r 1), .JAL (2096124,r 1)⟩,
   ⟨856, .base 0x07813503, .LOAD (120,r 2,r 10,false,8), .LOAD (120,r 2,r 10,false,8)⟩,
   ⟨860, .base 0x00050b93, .ITYPE (0,r 10,r 23,.ADDI), .ITYPE (0,r 10,r 23,.ADDI)⟩,
   ⟨864, .base 0x00050713, .ITYPE (0,r 10,r 14,.ADDI), .ITYPE (0,r 10,r 14,.ADDI)⟩,
   ⟨868, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
   ⟨872, .base 0x00000593, .ITYPE (0,r 0,r 11,.ADDI), .ITYPE (0,r 0,r 11,.ADDI)⟩,
   ⟨876, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨880, .base 0x000b0693, .ITYPE (0,r 22,r 13,.ADDI), .ITYPE (0,r 22,r 13,.ADDI)⟩,
   ⟨884, .base 0x06b13823, .STORE (112,r 11,r 2,8), .STORE (112,r 11,r 2,8)⟩,
   ⟨888, .base 0x06c13c23, .STORE (120,r 12,r 2,8), .STORE (120,r 12,r 2,8)⟩,
   ⟨892, .base 0x08d13023, .STORE (128,r 13,r 2,8), .STORE (128,r 13,r 2,8)⟩,
   ⟨896, .base 0x08e13423, .STORE (136,r 14,r 2,8), .STORE (136,r 14,r 2,8)⟩,
   ⟨900, .base 0x0aa13023, .STORE (160,r 10,r 2,8), .STORE (160,r 10,r 2,8)⟩,
   ⟨904, .base 0x07010513, .ITYPE (112,r 2,r 10,.ADDI), .ITYPE (112,r 2,r 10,.ADDI)⟩,
   ⟨908, .base 0x07810593, .ITYPE (120,r 2,r 11,.ADDI), .ITYPE (120,r 2,r 11,.ADDI)⟩,
   ⟨912, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨916, .base 0x08810693, .ITYPE (136,r 2,r 13,.ADDI), .ITYPE (136,r 2,r 13,.ADDI)⟩,
   ⟨920, .base 0x09010713, .ITYPE (144,r 2,r 14,.ADDI), .ITYPE (144,r 2,r 14,.ADDI)⟩,
   ⟨924, .base 0xb35ff0ef, .JAL (2095924,r 1), .JAL (2095924,r 1)⟩,
   ⟨928, .base 0x0a013503, .LOAD (160,r 2,r 10,false,8), .LOAD (160,r 2,r 10,false,8)⟩,
   ⟨932, .base 0x09014283, .LOAD (144,r 2,r 5,true,1), .LOAD (144,r 2,r 5,true,1)⟩,
   ⟨936, .base 0x00550023, .STORE (0,r 5,r 10,1), .STORE (0,r 5,r 10,1)⟩,
   ⟨940, .base 0x09114283, .LOAD (145,r 2,r 5,true,1), .LOAD (145,r 2,r 5,true,1)⟩,
   ⟨944, .base 0x005500a3, .STORE (1,r 5,r 10,1), .STORE (1,r 5,r 10,1)⟩,
   ⟨948, .base 0x09214283, .LOAD (146,r 2,r 5,true,1), .LOAD (146,r 2,r 5,true,1)⟩,
   ⟨952, .base 0x00550123, .STORE (2,r 5,r 10,1), .STORE (2,r 5,r 10,1)⟩,
   ⟨956, .base 0x09314283, .LOAD (147,r 2,r 5,true,1), .LOAD (147,r 2,r 5,true,1)⟩,
   ⟨960, .base 0x005501a3, .STORE (3,r 5,r 10,1), .STORE (3,r 5,r 10,1)⟩,
   ⟨964, .base 0x09414283, .LOAD (148,r 2,r 5,true,1), .LOAD (148,r 2,r 5,true,1)⟩,
   ⟨968, .base 0x00550223, .STORE (4,r 5,r 10,1), .STORE (4,r 5,r 10,1)⟩,
   ⟨972, .base 0x09514283, .LOAD (149,r 2,r 5,true,1), .LOAD (149,r 2,r 5,true,1)⟩,
   ⟨976, .base 0x005502a3, .STORE (5,r 5,r 10,1), .STORE (5,r 5,r 10,1)⟩,
   ⟨980, .base 0x09614283, .LOAD (150,r 2,r 5,true,1), .LOAD (150,r 2,r 5,true,1)⟩,
   ⟨984, .base 0x00550323, .STORE (6,r 5,r 10,1), .STORE (6,r 5,r 10,1)⟩,
   ⟨988, .base 0x09714283, .LOAD (151,r 2,r 5,true,1), .LOAD (151,r 2,r 5,true,1)⟩,
   ⟨992, .base 0x005503a3, .STORE (7,r 5,r 10,1), .STORE (7,r 5,r 10,1)⟩,
   ⟨996, .base 0x09814283, .LOAD (152,r 2,r 5,true,1), .LOAD (152,r 2,r 5,true,1)⟩,
   ⟨1000, .base 0x00550423, .STORE (8,r 5,r 10,1), .STORE (8,r 5,r 10,1)⟩,
   ⟨1004, .base 0x09914283, .LOAD (153,r 2,r 5,true,1), .LOAD (153,r 2,r 5,true,1)⟩,
   ⟨1008, .base 0x005504a3, .STORE (9,r 5,r 10,1), .STORE (9,r 5,r 10,1)⟩,
   ⟨1012, .base 0x09a14283, .LOAD (154,r 2,r 5,true,1), .LOAD (154,r 2,r 5,true,1)⟩,
   ⟨1016, .base 0x00550523, .STORE (10,r 5,r 10,1), .STORE (10,r 5,r 10,1)⟩,
   ⟨1020, .base 0x09b14283, .LOAD (155,r 2,r 5,true,1), .LOAD (155,r 2,r 5,true,1)⟩,
   ⟨1024, .base 0x005505a3, .STORE (11,r 5,r 10,1), .STORE (11,r 5,r 10,1)⟩,
   ⟨1028, .base 0x00c50513, .ITYPE (12,r 10,r 10,.ADDI), .ITYPE (12,r 10,r 10,.ADDI)⟩,
   ⟨1032, .base 0x017509b3, .RTYPE (r 23,r 10,r 19,.ADD), .RTYPE (r 23,r 10,r 19,.ADD)⟩,
   ⟨1036, .base 0x04093283, .LOAD (64,r 18,r 5,false,8), .LOAD (64,r 18,r 5,false,8)⟩,
   ⟨1040, .base 0x417282b3, .RTYPE (r 23,r 5,r 5,.SUB), .RTYPE (r 23,r 5,r 5,.SUB)⟩,
   ⟨1044, .base 0x04593023, .STORE (64,r 5,r 18,8), .STORE (64,r 5,r 18,8)⟩,
   ⟨1048, .base 0xeddff06f, .JAL (2096860,r 0), .JAL (2096860,r 0)⟩,
   ⟨1052, .base 0x008af293, .ITYPE (8,r 21,r 5,.ANDI), .ITYPE (8,r 21,r 5,.ANDI)⟩,
   ⟨1056, .base 0x0c028463, .BTYPE (200,r 0,r 5,.BEQ), .BTYPE (200,r 0,r 5,.BEQ)⟩,
   ⟨1060, .base 0x010af293, .ITYPE (16,r 21,r 5,.ANDI), .ITYPE (16,r 21,r 5,.ANDI)⟩,
   ⟨1064, .base 0x0c029063, .BTYPE (192,r 0,r 5,.BNE), .BTYPE (192,r 0,r 5,.BNE)⟩,
   ⟨1068, .base 0x413a02b3, .RTYPE (r 19,r 20,r 5,.SUB), .RTYPE (r 19,r 20,r 5,.SUB)⟩,
   ⟨1072, .base 0x00c00313, .ITYPE (12,r 0,r 6,.ADDI), .ITYPE (12,r 0,r 6,.ADDI)⟩,
   ⟨1076, .base 0x0c62e263, .BTYPE (196,r 6,r 5,.BLTU), .BTYPE (196,r 6,r 5,.BLTU)⟩,
   ⟨1080, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
   ⟨1084, .base 0x00100593, .ITYPE (1,r 0,r 11,.ADDI), .ITYPE (1,r 0,r 11,.ADDI)⟩,
   ⟨1088, .base 0x00400613, .ITYPE (4,r 0,r 12,.ADDI), .ITYPE (4,r 0,r 12,.ADDI)⟩,
   ⟨1092, .base 0x000b0693, .ITYPE (0,r 22,r 13,.ADDI), .ITYPE (0,r 22,r 13,.ADDI)⟩,
   ⟨1096, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨1100, .base 0x06b13823, .STORE (112,r 11,r 2,8), .STORE (112,r 11,r 2,8)⟩,
   ⟨1104, .base 0x06c13c23, .STORE (120,r 12,r 2,8), .STORE (120,r 12,r 2,8)⟩,
   ⟨1108, .base 0x08d13023, .STORE (128,r 13,r 2,8), .STORE (128,r 13,r 2,8)⟩,
   ⟨1112, .base 0x08e13423, .STORE (136,r 14,r 2,8), .STORE (136,r 14,r 2,8)⟩,
   ⟨1116, .base 0x0aa13023, .STORE (160,r 10,r 2,8), .STORE (160,r 10,r 2,8)⟩,
   ⟨1120, .base 0x07010513, .ITYPE (112,r 2,r 10,.ADDI), .ITYPE (112,r 2,r 10,.ADDI)⟩,
   ⟨1124, .base 0x07810593, .ITYPE (120,r 2,r 11,.ADDI), .ITYPE (120,r 2,r 11,.ADDI)⟩,
   ⟨1128, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨1132, .base 0x08810693, .ITYPE (136,r 2,r 13,.ADDI), .ITYPE (136,r 2,r 13,.ADDI)⟩,
   ⟨1136, .base 0x09010713, .ITYPE (144,r 2,r 14,.ADDI), .ITYPE (144,r 2,r 14,.ADDI)⟩,
   ⟨1140, .base 0xa5dff0ef, .JAL (2095708,r 1), .JAL (2095708,r 1)⟩,
   ⟨1144, .base 0x0a013503, .LOAD (160,r 2,r 10,false,8), .LOAD (160,r 2,r 10,false,8)⟩,
   ⟨1148, .base 0x09014283, .LOAD (144,r 2,r 5,true,1), .LOAD (144,r 2,r 5,true,1)⟩,
   ⟨1152, .base 0x00550023, .STORE (0,r 5,r 10,1), .STORE (0,r 5,r 10,1)⟩,
   ⟨1156, .base 0x09114283, .LOAD (145,r 2,r 5,true,1), .LOAD (145,r 2,r 5,true,1)⟩,
   ⟨1160, .base 0x005500a3, .STORE (1,r 5,r 10,1), .STORE (1,r 5,r 10,1)⟩,
   ⟨1164, .base 0x09214283, .LOAD (146,r 2,r 5,true,1), .LOAD (146,r 2,r 5,true,1)⟩,
   ⟨1168, .base 0x00550123, .STORE (2,r 5,r 10,1), .STORE (2,r 5,r 10,1)⟩,
   ⟨1172, .base 0x09314283, .LOAD (147,r 2,r 5,true,1), .LOAD (147,r 2,r 5,true,1)⟩,
   ⟨1176, .base 0x005501a3, .STORE (3,r 5,r 10,1), .STORE (3,r 5,r 10,1)⟩,
   ⟨1180, .base 0x09414283, .LOAD (148,r 2,r 5,true,1), .LOAD (148,r 2,r 5,true,1)⟩,
   ⟨1184, .base 0x00550223, .STORE (4,r 5,r 10,1), .STORE (4,r 5,r 10,1)⟩,
   ⟨1188, .base 0x09514283, .LOAD (149,r 2,r 5,true,1), .LOAD (149,r 2,r 5,true,1)⟩,
   ⟨1192, .base 0x005502a3, .STORE (5,r 5,r 10,1), .STORE (5,r 5,r 10,1)⟩,
   ⟨1196, .base 0x09614283, .LOAD (150,r 2,r 5,true,1), .LOAD (150,r 2,r 5,true,1)⟩,
   ⟨1200, .base 0x00550323, .STORE (6,r 5,r 10,1), .STORE (6,r 5,r 10,1)⟩,
   ⟨1204, .base 0x09714283, .LOAD (151,r 2,r 5,true,1), .LOAD (151,r 2,r 5,true,1)⟩,
   ⟨1208, .base 0x005503a3, .STORE (7,r 5,r 10,1), .STORE (7,r 5,r 10,1)⟩,
   ⟨1212, .base 0x09814283, .LOAD (152,r 2,r 5,true,1), .LOAD (152,r 2,r 5,true,1)⟩,
   ⟨1216, .base 0x00550423, .STORE (8,r 5,r 10,1), .STORE (8,r 5,r 10,1)⟩,
   ⟨1220, .base 0x09914283, .LOAD (153,r 2,r 5,true,1), .LOAD (153,r 2,r 5,true,1)⟩,
   ⟨1224, .base 0x005504a3, .STORE (9,r 5,r 10,1), .STORE (9,r 5,r 10,1)⟩,
   ⟨1228, .base 0x09a14283, .LOAD (154,r 2,r 5,true,1), .LOAD (154,r 2,r 5,true,1)⟩,
   ⟨1232, .base 0x00550523, .STORE (10,r 5,r 10,1), .STORE (10,r 5,r 10,1)⟩,
   ⟨1236, .base 0x09b14283, .LOAD (155,r 2,r 5,true,1), .LOAD (155,r 2,r 5,true,1)⟩,
   ⟨1240, .base 0x005505a3, .STORE (11,r 5,r 10,1), .STORE (11,r 5,r 10,1)⟩,
   ⟨1244, .base 0x00c50513, .ITYPE (12,r 10,r 10,.ADDI), .ITYPE (12,r 10,r 10,.ADDI)⟩,
   ⟨1248, .base 0x00050993, .ITYPE (0,r 10,r 19,.ADDI), .ITYPE (0,r 10,r 19,.ADDI)⟩,
   ⟨1252, .base 0x010aea93, .ITYPE (16,r 21,r 21,.ORI), .ITYPE (16,r 21,r 21,.ORI)⟩,
   ⟨1256, .base 0x050af293, .ITYPE (80,r 21,r 5,.ANDI), .ITYPE (80,r 21,r 5,.ANDI)⟩,
   ⟨1260, .base 0x05000313, .ITYPE (80,r 0,r 6,.ADDI), .ITYPE (80,r 0,r 6,.ADDI)⟩,
   ⟨1264, .base 0x00629463, .BTYPE (8,r 6,r 5,.BNE), .BTYPE (8,r 6,r 5,.BNE)⟩,
   ⟨1268, .base 0x100aea93, .ITYPE (256,r 21,r 21,.ORI), .ITYPE (256,r 21,r 21,.ORI)⟩,
   ⟨1272, .base 0x01593c23, .STORE (24,r 21,r 18,8), .STORE (24,r 21,r 18,8)⟩,
   ⟨1276, .base 0x418982b3, .RTYPE (r 24,r 19,r 5,.SUB), .RTYPE (r 24,r 19,r 5,.SUB)⟩,
   ⟨1280, .base 0x005d3023, .STORE (0,r 5,r 26,8), .STORE (0,r 5,r 26,8)⟩,
   ⟨1284, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨1288, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨1292, .base 0x00813403, .LOAD (8,r 2,r 8,false,8), .LOAD (8,r 2,r 8,false,8)⟩,
   ⟨1296, .base 0x01013483, .LOAD (16,r 2,r 9,false,8), .LOAD (16,r 2,r 9,false,8)⟩,
   ⟨1300, .base 0x01813903, .LOAD (24,r 2,r 18,false,8), .LOAD (24,r 2,r 18,false,8)⟩,
   ⟨1304, .base 0x02013983, .LOAD (32,r 2,r 19,false,8), .LOAD (32,r 2,r 19,false,8)⟩,
   ⟨1308, .base 0x02813a03, .LOAD (40,r 2,r 20,false,8), .LOAD (40,r 2,r 20,false,8)⟩,
   ⟨1312, .base 0x03013a83, .LOAD (48,r 2,r 21,false,8), .LOAD (48,r 2,r 21,false,8)⟩,
   ⟨1316, .base 0x03813b03, .LOAD (56,r 2,r 22,false,8), .LOAD (56,r 2,r 22,false,8)⟩,
   ⟨1320, .base 0x04013b83, .LOAD (64,r 2,r 23,false,8), .LOAD (64,r 2,r 23,false,8)⟩,
   ⟨1324, .base 0x04813c03, .LOAD (72,r 2,r 24,false,8), .LOAD (72,r 2,r 24,false,8)⟩,
   ⟨1328, .base 0x05013c83, .LOAD (80,r 2,r 25,false,8), .LOAD (80,r 2,r 25,false,8)⟩,
   ⟨1332, .base 0x05813d03, .LOAD (88,r 2,r 26,false,8), .LOAD (88,r 2,r 26,false,8)⟩,
   ⟨1336, .base 0x06013d83, .LOAD (96,r 2,r 27,false,8), .LOAD (96,r 2,r 27,false,8)⟩,
   ⟨1340, .base 0x0b010113, .ITYPE (176,r 2,r 2,.ADDI), .ITYPE (176,r 2,r 2,.ADDI)⟩,
   ⟨1344, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 1348

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 9 => s.regs.get? .x9
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 18 => s.regs.get? .x18
  | .Regidx 26 => s.regs.get? .x26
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

def siteAt (index : Fin 337) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 337) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 337) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 337) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 337) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.YamuxEmit.RISCV64
