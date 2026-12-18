import Requirements.QResetRISCV64Equal
import Requirements.QEventRISCV64Equal
import Requirements.StreamHandleRISCV64Equal
import Requirements.QRoom
import Requirements.ChunkTakeRISCV64Equal
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract

noncomputable section

namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 30000

def sites : List Site :=
  [⟨0, .base 0xf7010113, .ITYPE (3952,r 2,r 2,.ADDI), .ITYPE (3952,r 2,r 2,.ADDI)⟩,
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
   ⟨60, .base 0x00060a13, .ITYPE (0,r 12,r 20,.ADDI), .ITYPE (0,r 12,r 20,.ADDI)⟩,
   ⟨64, .base 0x0005b483, .LOAD (0,r 11,r 9,false,8), .LOAD (0,r 11,r 9,false,8)⟩,
   ⟨68, .base 0x0085b903, .LOAD (8,r 11,r 18,false,8), .LOAD (8,r 11,r 18,false,8)⟩,
   ⟨72, .base 0x012c8933, .RTYPE (r 18,r 25,r 18,.ADD), .RTYPE (r 18,r 25,r 18,.ADD)⟩,
   ⟨76, .base 0x01893a83, .LOAD (24,r 18,r 21,false,8), .LOAD (24,r 18,r 21,false,8)⟩,
   ⟨80, .base 0x01093b03, .LOAD (16,r 18,r 22,false,8), .LOAD (16,r 18,r 22,false,8)⟩,
   ⟨84, .base 0x020af293, .ITYPE (32,r 21,r 5,.ANDI), .ITYPE (32,r 21,r 5,.ANDI)⟩,
   ⟨88, .base 0x02028463, .BTYPE (40,r 0,r 5,.BEQ), .BTYPE (40,r 0,r 5,.BEQ)⟩,
   ⟨92, .base 0x000b0e63, .BTYPE (28,r 0,r 22,.BEQ), .BTYPE (28,r 0,r 22,.BEQ)⟩,
   ⟨96, .base 0x07613823, .STORE (112,r 22,r 2,8), .STORE (112,r 22,r 2,8)⟩,
   ⟨100, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨104, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨108, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨112, .base 0xf90fa0ef, .JAL (2074512,r 1), .JAL (2074512,r 1)⟩,
   ⟨116, .base 0x20051463, .BTYPE (520,r 0,r 10,.BNE), .BTYPE (520,r 0,r 10,.BNE)⟩,
   ⟨120, .base 0x100aea93, .ITYPE (256,r 21,r 21,.ORI), .ITYPE (256,r 21,r 21,.ORI)⟩,
   ⟨124, .base 0x1f80006f, .JAL (504,r 0), .JAL (504,r 0)⟩,
   ⟨128, .base 0x002af293, .ITYPE (2,r 21,r 5,.ANDI), .ITYPE (2,r 21,r 5,.ANDI)⟩,
   ⟨132, .base 0x06028a63, .BTYPE (116,r 0,r 5,.BEQ), .BTYPE (116,r 0,r 5,.BEQ)⟩,
   ⟨136, .base 0x00300513, .ITYPE (3,r 0,r 10,.ADDI), .ITYPE (3,r 0,r 10,.ADDI)⟩,
   ⟨140, .base 0x02000593, .ITYPE (32,r 0,r 11,.ADDI), .ITYPE (32,r 0,r 11,.ADDI)⟩,
   ⟨144, .base 0x06a13823, .STORE (112,r 10,r 2,8), .STORE (112,r 10,r 2,8)⟩,
   ⟨148, .base 0x06b13c23, .STORE (120,r 11,r 2,8), .STORE (120,r 11,r 2,8)⟩,
   ⟨152, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨156, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨160, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨164, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨168, .base 0xed8fa0ef, .JAL (2074328,r 1), .JAL (2074328,r 1)⟩,
   ⟨172, .base 0x00051c63, .BTYPE (24,r 0,r 10,.BNE), .BTYPE (24,r 0,r 10,.BNE)⟩,
   ⟨176, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨180, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨184, .base 0x08013283, .LOAD (128,r 2,r 5,false,8), .LOAD (128,r 2,r 5,false,8)⟩,
   ⟨188, .base 0x00550533, .RTYPE (r 5,r 10,r 10,.ADD), .RTYPE (r 5,r 10,r 10,.ADD)⟩,
   ⟨192, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨196, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨200, .base 0x1a050a63, .BTYPE (436,r 0,r 10,.BEQ), .BTYPE (436,r 0,r 10,.BEQ)⟩,
   ⟨204, .base 0x00050993, .ITYPE (0,r 10,r 19,.ADDI), .ITYPE (0,r 10,r 19,.ADDI)⟩,
   ⟨208, .base 0x0099b823, .STORE (16,r 9,r 19,8), .STORE (16,r 9,r 19,8)⟩,
   ⟨212, .base 0x419902b3, .RTYPE (r 25,r 18,r 5,.SUB), .RTYPE (r 25,r 18,r 5,.SUB)⟩,
   ⟨216, .base 0x06513823, .STORE (112,r 5,r 2,8), .STORE (112,r 5,r 2,8)⟩,
   ⟨220, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨224, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨228, .base 0x07810613, .ITYPE (120,r 2,r 12,.ADDI), .ITYPE (120,r 2,r 12,.ADDI)⟩,
   ⟨232, .base 0xaf9f10ef, .JAL (2038520,r 1), .JAL (2038520,r 1)⟩,
   ⟨236, .base 0x07813283, .LOAD (120,r 2,r 5,false,8), .LOAD (120,r 2,r 5,false,8)⟩,
   ⟨240, .base 0x0059bc23, .STORE (24,r 5,r 19,8), .STORE (24,r 5,r 19,8)⟩,
   ⟨244, .base 0xffdafa93, .ITYPE (4093,r 21,r 21,.ANDI), .ITYPE (4093,r 21,r 21,.ANDI)⟩,
   ⟨248, .base 0x160b0e63, .BTYPE (380,r 0,r 22,.BEQ), .BTYPE (380,r 0,r 22,.BEQ)⟩,
   ⟨252, .base 0x05893283, .LOAD (88,r 18,r 5,false,8), .LOAD (88,r 18,r 5,false,8)⟩,
   ⟨256, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨260, .base 0x10628263, .BTYPE (260,r 6,r 5,.BEQ), .BTYPE (260,r 6,r 5,.BEQ)⟩,
   ⟨264, .base 0x508cb303, .LOAD (1288,r 25,r 6,false,8), .LOAD (1288,r 25,r 6,false,8)⟩,
   ⟨268, .base 0x16893383, .LOAD (360,r 18,r 7,false,8), .LOAD (360,r 18,r 7,false,8)⟩,
   ⟨272, .base 0x1663f263, .BTYPE (356,r 6,r 7,.BGEU), .BTYPE (356,r 6,r 7,.BGEU)⟩,
   ⟨276, .base 0x40730bb3, .RTYPE (r 7,r 6,r 23,.SUB), .RTYPE (r 7,r 6,r 23,.SUB)⟩,
   ⟨280, .base 0xff028293, .ITYPE (4080,r 5,r 5,.ADDI), .ITYPE (4080,r 5,r 5,.ADDI)⟩,
   ⟨284, .base 0x005c82b3, .RTYPE (r 5,r 25,r 5,.ADD), .RTYPE (r 5,r 25,r 5,.ADD)⟩,
   ⟨288, .base 0x0182b303, .LOAD (24,r 5,r 6,false,8), .LOAD (24,r 5,r 6,false,8)⟩,
   ⟨292, .base 0x0202b383, .LOAD (32,r 5,r 7,false,8), .LOAD (32,r 5,r 7,false,8)⟩,
   ⟨296, .base 0x40730333, .RTYPE (r 7,r 6,r 6,.SUB), .RTYPE (r 7,r 6,r 6,.SUB)⟩,
   ⟨300, .base 0x01737463, .BTYPE (8,r 23,r 6,.BGEU), .BTYPE (8,r 23,r 6,.BGEU)⟩,
   ⟨304, .base 0x00030b93, .ITYPE (0,r 6,r 23,.ADDI), .ITYPE (0,r 6,r 23,.ADDI)⟩,
   ⟨308, .base 0x00004337, .UTYPE (4,r 6,.LUI), .UTYPE (4,r 6,.LUI)⟩,
   ⟨312, .base 0x01737463, .BTYPE (8,r 23,r 6,.BGEU), .BTYPE (8,r 23,r 6,.BGEU)⟩,
   ⟨316, .base 0x00030b93, .ITYPE (0,r 6,r 23,.ADDI), .ITYPE (0,r 6,r 23,.ADDI)⟩,
   ⟨320, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨324, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨328, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨332, .base 0xe04fa0ef, .JAL (2074116,r 1), .JAL (2074116,r 1)⟩,
   ⟨336, .base 0x07013503, .LOAD (112,r 2,r 10,false,8), .LOAD (112,r 2,r 10,false,8)⟩,
   ⟨340, .base 0x02800293, .ITYPE (40,r 0,r 5,.ADDI), .ITYPE (40,r 0,r 5,.ADDI)⟩,
   ⟨344, .base 0x12a2f263, .BTYPE (292,r 10,r 5,.BGEU), .BTYPE (292,r 10,r 5,.BGEU)⟩,
   ⟨348, .base 0x40550533, .RTYPE (r 5,r 10,r 10,.SUB), .RTYPE (r 5,r 10,r 10,.SUB)⟩,
   ⟨352, .base 0x01757463, .BTYPE (8,r 23,r 10,.BGEU), .BTYPE (8,r 23,r 10,.BGEU)⟩,
   ⟨356, .base 0x00050b93, .ITYPE (0,r 10,r 23,.ADDI), .ITYPE (0,r 10,r 23,.ADDI)⟩,
   ⟨360, .base 0x027b8593, .ITYPE (39,r 23,r 11,.ADDI), .ITYPE (39,r 23,r 11,.ADDI)⟩,
   ⟨364, .base 0xff85f593, .ITYPE (4088,r 11,r 11,.ANDI), .ITYPE (4088,r 11,r 11,.ANDI)⟩,
   ⟨368, .base 0x00400513, .ITYPE (4,r 0,r 10,.ADDI), .ITYPE (4,r 0,r 10,.ADDI)⟩,
   ⟨372, .base 0x06a13823, .STORE (112,r 10,r 2,8), .STORE (112,r 10,r 2,8)⟩,
   ⟨376, .base 0x06b13c23, .STORE (120,r 11,r 2,8), .STORE (120,r 11,r 2,8)⟩,
   ⟨380, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨384, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨388, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨392, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨396, .base 0xdf4fa0ef, .JAL (2074100,r 1), .JAL (2074100,r 1)⟩,
   ⟨400, .base 0x00051c63, .BTYPE (24,r 0,r 10,.BNE), .BTYPE (24,r 0,r 10,.BNE)⟩,
   ⟨404, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨408, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨412, .base 0x08013283, .LOAD (128,r 2,r 5,false,8), .LOAD (128,r 2,r 5,false,8)⟩,
   ⟨416, .base 0x00550533, .RTYPE (r 5,r 10,r 10,.ADD), .RTYPE (r 5,r 10,r 10,.ADD)⟩,
   ⟨420, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨424, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨428, .base 0x0c050863, .BTYPE (208,r 0,r 10,.BEQ), .BTYPE (208,r 0,r 10,.BEQ)⟩,
   ⟨432, .base 0x00050993, .ITYPE (0,r 10,r 19,.ADDI), .ITYPE (0,r 10,r 19,.ADDI)⟩,
   ⟨436, .base 0x0169b823, .STORE (16,r 22,r 19,8), .STORE (16,r 22,r 19,8)⟩,
   ⟨440, .base 0x0179bc23, .STORE (24,r 23,r 19,8), .STORE (24,r 23,r 19,8)⟩,
   ⟨444, .base 0x00090513, .ITYPE (0,r 18,r 10,.ADDI), .ITYPE (0,r 18,r 10,.ADDI)⟩,
   ⟨448, .base 0x02098593, .ITYPE (32,r 19,r 11,.ADDI), .ITYPE (32,r 19,r 11,.ADDI)⟩,
   ⟨452, .base 0x000b8613, .ITYPE (0,r 23,r 12,.ADDI), .ITYPE (0,r 23,r 12,.ADDI)⟩,
   ⟨456, .base 0x05853283, .LOAD (88,r 10,r 5,false,8), .LOAD (88,r 10,r 5,false,8)⟩,
   ⟨460, .base 0x41950533, .RTYPE (r 25,r 10,r 10,.SUB), .RTYPE (r 25,r 10,r 10,.SUB)⟩,
   ⟨464, .base 0x0075f313, .ITYPE (7,r 11,r 6,.ANDI), .ITYPE (7,r 11,r 6,.ANDI)⟩,
   ⟨468, .base 0x06513823, .STORE (112,r 5,r 2,8), .STORE (112,r 5,r 2,8)⟩,
   ⟨472, .base 0x06c13c23, .STORE (120,r 12,r 2,8), .STORE (120,r 12,r 2,8)⟩,
   ⟨476, .base 0x08a13023, .STORE (128,r 10,r 2,8), .STORE (128,r 10,r 2,8)⟩,
   ⟨480, .base 0x08613423, .STORE (136,r 6,r 2,8), .STORE (136,r 6,r 2,8)⟩,
   ⟨484, .base 0xff85f613, .ITYPE (4088,r 11,r 12,.ANDI), .ITYPE (4088,r 11,r 12,.ANDI)⟩,
   ⟨488, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨492, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨496, .base 0xf10f30ef, .JAL (2045712,r 1), .JAL (2045712,r 1)⟩,
   ⟨500, .base 0x07813503, .LOAD (120,r 2,r 10,false,8), .LOAD (120,r 2,r 10,false,8)⟩,
   ⟨504, .base 0x16893283, .LOAD (360,r 18,r 5,false,8), .LOAD (360,r 18,r 5,false,8)⟩,
   ⟨508, .base 0x017282b3, .RTYPE (r 23,r 5,r 5,.ADD), .RTYPE (r 23,r 5,r 5,.ADD)⟩,
   ⟨512, .base 0x16593423, .STORE (360,r 5,r 18,8), .STORE (360,r 5,r 18,8)⟩,
   ⟨516, .base 0xef9ff06f, .JAL (2096888,r 0), .JAL (2096888,r 0)⟩,
   ⟨520, .base 0x008af293, .ITYPE (8,r 21,r 5,.ANDI), .ITYPE (8,r 21,r 5,.ANDI)⟩,
   ⟨524, .base 0x04028c63, .BTYPE (88,r 0,r 5,.BEQ), .BTYPE (88,r 0,r 5,.BEQ)⟩,
   ⟨528, .base 0x010af293, .ITYPE (16,r 21,r 5,.ANDI), .ITYPE (16,r 21,r 5,.ANDI)⟩,
   ⟨532, .base 0x04029863, .BTYPE (80,r 0,r 5,.BNE), .BTYPE (80,r 0,r 5,.BNE)⟩,
   ⟨536, .base 0x00500513, .ITYPE (5,r 0,r 10,.ADDI), .ITYPE (5,r 0,r 10,.ADDI)⟩,
   ⟨540, .base 0x01800593, .ITYPE (24,r 0,r 11,.ADDI), .ITYPE (24,r 0,r 11,.ADDI)⟩,
   ⟨544, .base 0x06a13823, .STORE (112,r 10,r 2,8), .STORE (112,r 10,r 2,8)⟩,
   ⟨548, .base 0x06b13c23, .STORE (120,r 11,r 2,8), .STORE (120,r 11,r 2,8)⟩,
   ⟨552, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨556, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨560, .base 0x07010593, .ITYPE (112,r 2,r 11,.ADDI), .ITYPE (112,r 2,r 11,.ADDI)⟩,
   ⟨564, .base 0x08010613, .ITYPE (128,r 2,r 12,.ADDI), .ITYPE (128,r 2,r 12,.ADDI)⟩,
   ⟨568, .base 0xd48fa0ef, .JAL (2073928,r 1), .JAL (2073928,r 1)⟩,
   ⟨572, .base 0x00051c63, .BTYPE (24,r 0,r 10,.BNE), .BTYPE (24,r 0,r 10,.BNE)⟩,
   ⟨576, .base 0x5e0cb503, .LOAD (1504,r 25,r 10,false,8), .LOAD (1504,r 25,r 10,false,8)⟩,
   ⟨580, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨584, .base 0x08013283, .LOAD (128,r 2,r 5,false,8), .LOAD (128,r 2,r 5,false,8)⟩,
   ⟨588, .base 0x00550533, .RTYPE (r 5,r 10,r 10,.ADD), .RTYPE (r 5,r 10,r 10,.ADD)⟩,
   ⟨592, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨596, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨600, .base 0x02050263, .BTYPE (36,r 0,r 10,.BEQ), .BTYPE (36,r 0,r 10,.BEQ)⟩,
   ⟨604, .base 0x01653823, .STORE (16,r 22,r 10,8), .STORE (16,r 22,r 10,8)⟩,
   ⟨608, .base 0x010aea93, .ITYPE (16,r 21,r 21,.ORI), .ITYPE (16,r 21,r 21,.ORI)⟩,
   ⟨612, .base 0x050af293, .ITYPE (80,r 21,r 5,.ANDI), .ITYPE (80,r 21,r 5,.ANDI)⟩,
   ⟨616, .base 0x05000313, .ITYPE (80,r 0,r 6,.ADDI), .ITYPE (80,r 0,r 6,.ADDI)⟩,
   ⟨620, .base 0x00629463, .BTYPE (8,r 6,r 5,.BNE), .BTYPE (8,r 6,r 5,.BNE)⟩,
   ⟨624, .base 0x100aea93, .ITYPE (256,r 21,r 21,.ORI), .ITYPE (256,r 21,r 21,.ORI)⟩,
   ⟨628, .base 0x00000293, .ITYPE (0,r 0,r 5,.ADDI), .ITYPE (0,r 0,r 5,.ADDI)⟩,
   ⟨632, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨636, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨640, .base 0x01593c23, .STORE (24,r 21,r 18,8), .STORE (24,r 21,r 18,8)⟩,
   ⟨644, .base 0x005a3023, .STORE (0,r 5,r 20,8), .STORE (0,r 5,r 20,8)⟩,
   ⟨648, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨652, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨656, .base 0x00813403, .LOAD (8,r 2,r 8,false,8), .LOAD (8,r 2,r 8,false,8)⟩,
   ⟨660, .base 0x01013483, .LOAD (16,r 2,r 9,false,8), .LOAD (16,r 2,r 9,false,8)⟩,
   ⟨664, .base 0x01813903, .LOAD (24,r 2,r 18,false,8), .LOAD (24,r 2,r 18,false,8)⟩,
   ⟨668, .base 0x02013983, .LOAD (32,r 2,r 19,false,8), .LOAD (32,r 2,r 19,false,8)⟩,
   ⟨672, .base 0x02813a03, .LOAD (40,r 2,r 20,false,8), .LOAD (40,r 2,r 20,false,8)⟩,
   ⟨676, .base 0x03013a83, .LOAD (48,r 2,r 21,false,8), .LOAD (48,r 2,r 21,false,8)⟩,
   ⟨680, .base 0x03813b03, .LOAD (56,r 2,r 22,false,8), .LOAD (56,r 2,r 22,false,8)⟩,
   ⟨684, .base 0x04013b83, .LOAD (64,r 2,r 23,false,8), .LOAD (64,r 2,r 23,false,8)⟩,
   ⟨688, .base 0x04813c03, .LOAD (72,r 2,r 24,false,8), .LOAD (72,r 2,r 24,false,8)⟩,
   ⟨692, .base 0x05013c83, .LOAD (80,r 2,r 25,false,8), .LOAD (80,r 2,r 25,false,8)⟩,
   ⟨696, .base 0x05813d03, .LOAD (88,r 2,r 26,false,8), .LOAD (88,r 2,r 26,false,8)⟩,
   ⟨700, .base 0x06013d83, .LOAD (96,r 2,r 27,false,8), .LOAD (96,r 2,r 27,false,8)⟩,
   ⟨704, .base 0x09010113, .ITYPE (144,r 2,r 2,.ADDI), .ITYPE (144,r 2,r 2,.ADDI)⟩,
   ⟨708, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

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

def executableExtent : Nat := 712

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 18 => s.regs.get? .x18
  | .Regidx 19 => s.regs.get? .x19
  | .Regidx 20 => s.regs.get? .x20
  | .Regidx 25 => s.regs.get? .x25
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

def siteAt (index : Fin 178) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 178) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 178) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 178) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 178) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.QuicEmit.RISCV64
