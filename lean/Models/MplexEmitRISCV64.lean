import Requirements.MplexHeaderRISCV64Equal
import Requirements.ChunkTakeRISCV64Equal
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract

noncomputable section

namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 30000

def sites : List Site :=
  [⟨0, .base 0xf2010113, .ITYPE (3872,r 2,r 2,.ADDI), .ITYPE (3872,r 2,r 2,.ADDI)⟩,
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
   ⟨64, .base 0x0085b903, .LOAD (8,r 11,r 18,false,8), .LOAD (8,r 11,r 18,false,8)⟩,
   ⟨68, .base 0x0105b483, .LOAD (16,r 11,r 9,false,8), .LOAD (16,r 11,r 9,false,8)⟩,
   ⟨72, .base 0x0185ba03, .LOAD (24,r 11,r 20,false,8), .LOAD (24,r 11,r 20,false,8)⟩,
   ⟨76, .base 0x012c8933, .RTYPE (r 18,r 25,r 18,.ADD), .RTYPE (r 18,r 25,r 18,.ADD)⟩,
   ⟨80, .base 0x009604b3, .RTYPE (r 9,r 12,r 9,.ADD), .RTYPE (r 9,r 12,r 9,.ADD)⟩,
   ⟨84, .base 0x00048993, .ITYPE (0,r 9,r 19,.ADDI), .ITYPE (0,r 9,r 19,.ADDI)⟩,
   ⟨88, .base 0x01448a33, .RTYPE (r 20,r 9,r 20,.ADD), .RTYPE (r 20,r 9,r 20,.ADD)⟩,
   ⟨92, .base 0x01893a83, .LOAD (24,r 18,r 21,false,8), .LOAD (24,r 18,r 21,false,8)⟩,
   ⟨96, .base 0x01093b03, .LOAD (16,r 18,r 22,false,8), .LOAD (16,r 18,r 22,false,8)⟩,
   ⟨100, .base 0x020af293, .ITYPE (32,r 21,r 5,.ANDI), .ITYPE (32,r 21,r 5,.ANDI)⟩,
   ⟨104, .base 0x02028063, .BTYPE (32,r 0,r 5,.BEQ), .BTYPE (32,r 0,r 5,.BEQ)⟩,
   ⟨108, .base 0x413a02b3, .RTYPE (r 19,r 20,r 5,.SUB), .RTYPE (r 19,r 20,r 5,.SUB)⟩,
   ⟨112, .base 0x01000313, .ITYPE (16,r 0,r 6,.ADDI), .ITYPE (16,r 0,r 6,.ADDI)⟩,
   ⟨116, .base 0x1e62e063, .BTYPE (480,r 6,r 5,.BLTU), .BTYPE (480,r 6,r 5,.BLTU)⟩,
   ⟨120, .base 0x001afb93, .ITYPE (1,r 21,r 23,.ANDI), .ITYPE (1,r 21,r 23,.ANDI)⟩,
   ⟨124, .base 0x005b8b93, .ITYPE (5,r 23,r 23,.ADDI), .ITYPE (5,r 23,r 23,.ADDI)⟩,
   ⟨128, .base 0x00000c13, .ITYPE (0,r 0,r 24,.ADDI), .ITYPE (0,r 0,r 24,.ADDI)⟩,
   ⟨132, .base 0x0d40006f, .JAL (212,r 0), .JAL (212,r 0)⟩,
   ⟨136, .base 0x002af293, .ITYPE (2,r 21,r 5,.ANDI), .ITYPE (2,r 21,r 5,.ANDI)⟩,
   ⟨140, .base 0x04028463, .BTYPE (72,r 0,r 5,.BEQ), .BTYPE (72,r 0,r 5,.BEQ)⟩,
   ⟨144, .base 0x413a02b3, .RTYPE (r 19,r 20,r 5,.SUB), .RTYPE (r 19,r 20,r 5,.SUB)⟩,
   ⟨148, .base 0x03000313, .ITYPE (48,r 0,r 6,.ADDI), .ITYPE (48,r 0,r 6,.ADDI)⟩,
   ⟨152, .base 0x1a62ee63, .BTYPE (444,r 6,r 5,.BLTU), .BTYPE (444,r 6,r 5,.BLTU)⟩,
   ⟨156, .base 0x00000b93, .ITYPE (0,r 0,r 23,.ADDI), .ITYPE (0,r 0,r 23,.ADDI)⟩,
   ⟨160, .base 0x00000c13, .ITYPE (0,r 0,r 24,.ADDI), .ITYPE (0,r 0,r 24,.ADDI)⟩,
   ⟨164, .base 0x000b0293, .ITYPE (0,r 22,r 5,.ADDI), .ITYPE (0,r 22,r 5,.ADDI)⟩,
   ⟨168, .base 0x00a00393, .ITYPE (10,r 0,r 7,.ADDI), .ITYPE (10,r 0,r 7,.ADDI)⟩,
   ⟨172, .base 0x07010f13, .ITYPE (112,r 2,r 30,.ADDI), .ITYPE (112,r 2,r 30,.ADDI)⟩,
   ⟨176, .base 0x0272de33, .DIV (r 7,r 5,r 28,true), .DIV (r 7,r 5,r 28,true)⟩,
   ⟨180, .base 0x0272feb3, .REM (r 7,r 5,r 29,true), .REM (r 7,r 5,r 29,true)⟩,
   ⟨184, .base 0x030e8e93, .ITYPE (48,r 29,r 29,.ADDI), .ITYPE (48,r 29,r 29,.ADDI)⟩,
   ⟨188, .base 0x018f0fb3, .RTYPE (r 24,r 30,r 31,.ADD), .RTYPE (r 24,r 30,r 31,.ADD)⟩,
   ⟨192, .base 0x01df8023, .STORE (0,r 29,r 31,1), .STORE (0,r 29,r 31,1)⟩,
   ⟨196, .base 0x001c0c13, .ITYPE (1,r 24,r 24,.ADDI), .ITYPE (1,r 24,r 24,.ADDI)⟩,
   ⟨200, .base 0x000e0293, .ITYPE (0,r 28,r 5,.ADDI), .ITYPE (0,r 28,r 5,.ADDI)⟩,
   ⟨204, .base 0xfe0292e3, .BTYPE (8164,r 0,r 5,.BNE), .BTYPE (8164,r 0,r 5,.BNE)⟩,
   ⟨208, .base 0x0880006f, .JAL (136,r 0), .JAL (136,r 0)⟩,
   ⟨212, .base 0x05893283, .LOAD (88,r 18,r 5,false,8), .LOAD (88,r 18,r 5,false,8)⟩,
   ⟨216, .base 0xfff00313, .ITYPE (4095,r 0,r 6,.ADDI), .ITYPE (4095,r 0,r 6,.ADDI)⟩,
   ⟨220, .base 0x02628c63, .BTYPE (56,r 6,r 5,.BEQ), .BTYPE (56,r 6,r 5,.BEQ)⟩,
   ⟨224, .base 0x413a03b3, .RTYPE (r 19,r 20,r 7,.SUB), .RTYPE (r 19,r 20,r 7,.SUB)⟩,
   ⟨228, .base 0x01100313, .ITYPE (17,r 0,r 6,.ADDI), .ITYPE (17,r 0,r 6,.ADDI)⟩,
   ⟨232, .base 0x1663e663, .BTYPE (364,r 6,r 7,.BLTU), .BTYPE (364,r 6,r 7,.BLTU)⟩,
   ⟨236, .base 0xff038393, .ITYPE (4080,r 7,r 7,.ADDI), .ITYPE (4080,r 7,r 7,.ADDI)⟩,
   ⟨240, .base 0x005c82b3, .RTYPE (r 5,r 25,r 5,.ADD), .RTYPE (r 5,r 25,r 5,.ADD)⟩,
   ⟨244, .base 0x0082b303, .LOAD (8,r 5,r 6,false,8), .LOAD (8,r 5,r 6,false,8)⟩,
   ⟨248, .base 0x0102be03, .LOAD (16,r 5,r 28,false,8), .LOAD (16,r 5,r 28,false,8)⟩,
   ⟨252, .base 0x41c30c33, .RTYPE (r 28,r 6,r 24,.SUB), .RTYPE (r 28,r 6,r 24,.SUB)⟩,
   ⟨256, .base 0x007c6463, .BTYPE (8,r 7,r 24,.BLTU), .BTYPE (8,r 7,r 24,.BLTU)⟩,
   ⟨260, .base 0x00038c13, .ITYPE (0,r 7,r 24,.ADDI), .ITYPE (0,r 7,r 24,.ADDI)⟩,
   ⟨264, .base 0x001afb93, .ITYPE (1,r 21,r 23,.ANDI), .ITYPE (1,r 21,r 23,.ANDI)⟩,
   ⟨268, .base 0x001b8b93, .ITYPE (1,r 23,r 23,.ADDI), .ITYPE (1,r 23,r 23,.ADDI)⟩,
   ⟨272, .base 0x0480006f, .JAL (72,r 0), .JAL (72,r 0)⟩,
   ⟨276, .base 0x008af293, .ITYPE (8,r 21,r 5,.ANDI), .ITYPE (8,r 21,r 5,.ANDI)⟩,
   ⟨280, .base 0x02028463, .BTYPE (40,r 0,r 5,.BEQ), .BTYPE (40,r 0,r 5,.BEQ)⟩,
   ⟨284, .base 0x010af293, .ITYPE (16,r 21,r 5,.ANDI), .ITYPE (16,r 21,r 5,.ANDI)⟩,
   ⟨288, .base 0x02029063, .BTYPE (32,r 0,r 5,.BNE), .BTYPE (32,r 0,r 5,.BNE)⟩,
   ⟨292, .base 0x413a02b3, .RTYPE (r 19,r 20,r 5,.SUB), .RTYPE (r 19,r 20,r 5,.SUB)⟩,
   ⟨296, .base 0x01000313, .ITYPE (16,r 0,r 6,.ADDI), .ITYPE (16,r 0,r 6,.ADDI)⟩,
   ⟨300, .base 0x1262e463, .BTYPE (296,r 6,r 5,.BLTU), .BTYPE (296,r 6,r 5,.BLTU)⟩,
   ⟨304, .base 0x001afb93, .ITYPE (1,r 21,r 23,.ANDI), .ITYPE (1,r 21,r 23,.ANDI)⟩,
   ⟨308, .base 0x003b8b93, .ITYPE (3,r 23,r 23,.ADDI), .ITYPE (3,r 23,r 23,.ADDI)⟩,
   ⟨312, .base 0x00000c13, .ITYPE (0,r 0,r 24,.ADDI), .ITYPE (0,r 0,r 24,.ADDI)⟩,
   ⟨316, .base 0x01c0006f, .JAL (28,r 0), .JAL (28,r 0)⟩,
   ⟨320, .base 0x040af293, .ITYPE (64,r 21,r 5,.ANDI), .ITYPE (64,r 21,r 5,.ANDI)⟩,
   ⟨324, .base 0x10028863, .BTYPE (272,r 0,r 5,.BEQ), .BTYPE (272,r 0,r 5,.BEQ)⟩,
   ⟨328, .base 0x010af293, .ITYPE (16,r 21,r 5,.ANDI), .ITYPE (16,r 21,r 5,.ANDI)⟩,
   ⟨332, .base 0x10028463, .BTYPE (264,r 0,r 5,.BEQ), .BTYPE (264,r 0,r 5,.BEQ)⟩,
   ⟨336, .base 0x100aea93, .ITYPE (256,r 21,r 21,.ORI), .ITYPE (256,r 21,r 21,.ORI)⟩,
   ⟨340, .base 0x1000006f, .JAL (256,r 0), .JAL (256,r 0)⟩,
   ⟨344, .base 0x003b1593, .SHIFTIOP (3,r 22,r 11,.SLLI), .SHIFTIOP (3,r 22,r 11,.SLLI)⟩,
   ⟨348, .base 0x0175e5b3, .RTYPE (r 23,r 11,r 11,.OR), .RTYPE (r 23,r 11,r 11,.OR)⟩,
   ⟨352, .base 0x000c0613, .ITYPE (0,r 24,r 12,.ADDI), .ITYPE (0,r 24,r 12,.ADDI)⟩,
   ⟨356, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
   ⟨360, .base 0x08b13823, .STORE (144,r 11,r 2,8), .STORE (144,r 11,r 2,8)⟩,
   ⟨364, .base 0x08c13c23, .STORE (152,r 12,r 2,8), .STORE (152,r 12,r 2,8)⟩,
   ⟨368, .base 0x0ca13823, .STORE (208,r 10,r 2,8), .STORE (208,r 10,r 2,8)⟩,
   ⟨372, .base 0x09010513, .ITYPE (144,r 2,r 10,.ADDI), .ITYPE (144,r 2,r 10,.ADDI)⟩,
   ⟨376, .base 0x0a010593, .ITYPE (160,r 2,r 11,.ADDI), .ITYPE (160,r 2,r 11,.ADDI)⟩,
   ⟨380, .base 0x865ff0ef, .JAL (2095204,r 1), .JAL (2095204,r 1)⟩,
   ⟨384, .base 0x0d013503, .LOAD (208,r 2,r 10,false,8), .LOAD (208,r 2,r 10,false,8)⟩,
   ⟨388, .base 0x0a013583, .LOAD (160,r 2,r 11,false,8), .LOAD (160,r 2,r 11,false,8)⟩,
   ⟨392, .base 0x0a810613, .ITYPE (168,r 2,r 12,.ADDI), .ITYPE (168,r 2,r 12,.ADDI)⟩,
   ⟨396, .base 0x00064683, .LOAD (0,r 12,r 13,true,1), .LOAD (0,r 12,r 13,true,1)⟩,
   ⟨400, .base 0x00d50023, .STORE (0,r 13,r 10,1), .STORE (0,r 13,r 10,1)⟩,
   ⟨404, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨408, .base 0x00150513, .ITYPE (1,r 10,r 10,.ADDI), .ITYPE (1,r 10,r 10,.ADDI)⟩,
   ⟨412, .base 0xfff58593, .ITYPE (4095,r 11,r 11,.ADDI), .ITYPE (4095,r 11,r 11,.ADDI)⟩,
   ⟨416, .base 0xfe0596e3, .BTYPE (8172,r 0,r 11,.BNE), .BTYPE (8172,r 0,r 11,.BNE)⟩,
   ⟨420, .base 0x0b813583, .LOAD (184,r 2,r 11,false,8), .LOAD (184,r 2,r 11,false,8)⟩,
   ⟨424, .base 0x0c010613, .ITYPE (192,r 2,r 12,.ADDI), .ITYPE (192,r 2,r 12,.ADDI)⟩,
   ⟨428, .base 0x00064683, .LOAD (0,r 12,r 13,true,1), .LOAD (0,r 12,r 13,true,1)⟩,
   ⟨432, .base 0x00d50023, .STORE (0,r 13,r 10,1), .STORE (0,r 13,r 10,1)⟩,
   ⟨436, .base 0x00160613, .ITYPE (1,r 12,r 12,.ADDI), .ITYPE (1,r 12,r 12,.ADDI)⟩,
   ⟨440, .base 0x00150513, .ITYPE (1,r 10,r 10,.ADDI), .ITYPE (1,r 10,r 10,.ADDI)⟩,
   ⟨444, .base 0xfff58593, .ITYPE (4095,r 11,r 11,.ADDI), .ITYPE (4095,r 11,r 11,.ADDI)⟩,
   ⟨448, .base 0xfe0596e3, .BTYPE (8172,r 0,r 11,.BNE), .BTYPE (8172,r 0,r 11,.BNE)⟩,
   ⟨452, .base 0x00050993, .ITYPE (0,r 10,r 19,.ADDI), .ITYPE (0,r 10,r 19,.ADDI)⟩,
   ⟨456, .base 0x000b8e63, .BTYPE (28,r 0,r 23,.BEQ), .BTYPE (28,r 0,r 23,.BEQ)⟩,
   ⟨460, .base 0x00300293, .ITYPE (3,r 0,r 5,.ADDI), .ITYPE (3,r 0,r 5,.ADDI)⟩,
   ⟨464, .base 0x025bec63, .BTYPE (56,r 5,r 23,.BLTU), .BTYPE (56,r 5,r 23,.BLTU)⟩,
   ⟨468, .base 0x00500293, .ITYPE (5,r 0,r 5,.ADDI), .ITYPE (5,r 0,r 5,.ADDI)⟩,
   ⟨472, .base 0x065bea63, .BTYPE (116,r 5,r 23,.BLTU), .BTYPE (116,r 5,r 23,.BLTU)⟩,
   ⟨476, .base 0x100aea93, .ITYPE (256,r 21,r 21,.ORI), .ITYPE (256,r 21,r 21,.ORI)⟩,
   ⟨480, .base 0x0740006f, .JAL (116,r 0), .JAL (116,r 0)⟩,
   ⟨484, .base 0x07010f13, .ITYPE (112,r 2,r 30,.ADDI), .ITYPE (112,r 2,r 30,.ADDI)⟩,
   ⟨488, .base 0xfffc0c13, .ITYPE (4095,r 24,r 24,.ADDI), .ITYPE (4095,r 24,r 24,.ADDI)⟩,
   ⟨492, .base 0x018f0fb3, .RTYPE (r 24,r 30,r 31,.ADD), .RTYPE (r 24,r 30,r 31,.ADD)⟩,
   ⟨496, .base 0x000fc283, .LOAD (0,r 31,r 5,true,1), .LOAD (0,r 31,r 5,true,1)⟩,
   ⟨500, .base 0x00598023, .STORE (0,r 5,r 19,1), .STORE (0,r 5,r 19,1)⟩,
   ⟨504, .base 0x00198993, .ITYPE (1,r 19,r 19,.ADDI), .ITYPE (1,r 19,r 19,.ADDI)⟩,
   ⟨508, .base 0xfe0c16e3, .BTYPE (8172,r 0,r 24,.BNE), .BTYPE (8172,r 0,r 24,.BNE)⟩,
   ⟨512, .base 0xffdafa93, .ITYPE (4093,r 21,r 21,.ANDI), .ITYPE (4093,r 21,r 21,.ANDI)⟩,
   ⟨516, .base 0xed1ff06f, .JAL (2096848,r 0), .JAL (2096848,r 0)⟩,
   ⟨520, .base 0x00090513, .ITYPE (0,r 18,r 10,.ADDI), .ITYPE (0,r 18,r 10,.ADDI)⟩,
   ⟨524, .base 0x00098593, .ITYPE (0,r 19,r 11,.ADDI), .ITYPE (0,r 19,r 11,.ADDI)⟩,
   ⟨528, .base 0x000c0613, .ITYPE (0,r 24,r 12,.ADDI), .ITYPE (0,r 24,r 12,.ADDI)⟩,
   ⟨532, .base 0x05853283, .LOAD (88,r 10,r 5,false,8), .LOAD (88,r 10,r 5,false,8)⟩,
   ⟨536, .base 0x41950533, .RTYPE (r 25,r 10,r 10,.SUB), .RTYPE (r 25,r 10,r 10,.SUB)⟩,
   ⟨540, .base 0x0075f313, .ITYPE (7,r 11,r 6,.ANDI), .ITYPE (7,r 11,r 6,.ANDI)⟩,
   ⟨544, .base 0x08513823, .STORE (144,r 5,r 2,8), .STORE (144,r 5,r 2,8)⟩,
   ⟨548, .base 0x08c13c23, .STORE (152,r 12,r 2,8), .STORE (152,r 12,r 2,8)⟩,
   ⟨552, .base 0x0aa13023, .STORE (160,r 10,r 2,8), .STORE (160,r 10,r 2,8)⟩,
   ⟨556, .base 0x0a613423, .STORE (168,r 6,r 2,8), .STORE (168,r 6,r 2,8)⟩,
   ⟨560, .base 0xff85f613, .ITYPE (4088,r 11,r 12,.ANDI), .ITYPE (4088,r 11,r 12,.ANDI)⟩,
   ⟨564, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨568, .base 0x09010593, .ITYPE (144,r 2,r 11,.ADDI), .ITYPE (144,r 2,r 11,.ADDI)⟩,
   ⟨572, .base 0xfc4ff0ef, .JAL (2095044,r 1), .JAL (2095044,r 1)⟩,
   ⟨576, .base 0x09813503, .LOAD (152,r 2,r 10,false,8), .LOAD (152,r 2,r 10,false,8)⟩,
   ⟨580, .base 0x00a989b3, .RTYPE (r 10,r 19,r 19,.ADD), .RTYPE (r 10,r 19,r 19,.ADD)⟩,
   ⟨584, .base 0xe8dff06f, .JAL (2096780,r 0), .JAL (2096780,r 0)⟩,
   ⟨588, .base 0x010aea93, .ITYPE (16,r 21,r 21,.ORI), .ITYPE (16,r 21,r 21,.ORI)⟩,
   ⟨592, .base 0xef1ff06f, .JAL (2096880,r 0), .JAL (2096880,r 0)⟩,
   ⟨596, .base 0x01593c23, .STORE (24,r 21,r 18,8), .STORE (24,r 21,r 18,8)⟩,
   ⟨600, .base 0x409982b3, .RTYPE (r 9,r 19,r 5,.SUB), .RTYPE (r 9,r 19,r 5,.SUB)⟩,
   ⟨604, .base 0x005d3023, .STORE (0,r 5,r 26,8), .STORE (0,r 5,r 26,8)⟩,
   ⟨608, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨612, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨616, .base 0x00813403, .LOAD (8,r 2,r 8,false,8), .LOAD (8,r 2,r 8,false,8)⟩,
   ⟨620, .base 0x01013483, .LOAD (16,r 2,r 9,false,8), .LOAD (16,r 2,r 9,false,8)⟩,
   ⟨624, .base 0x01813903, .LOAD (24,r 2,r 18,false,8), .LOAD (24,r 2,r 18,false,8)⟩,
   ⟨628, .base 0x02013983, .LOAD (32,r 2,r 19,false,8), .LOAD (32,r 2,r 19,false,8)⟩,
   ⟨632, .base 0x02813a03, .LOAD (40,r 2,r 20,false,8), .LOAD (40,r 2,r 20,false,8)⟩,
   ⟨636, .base 0x03013a83, .LOAD (48,r 2,r 21,false,8), .LOAD (48,r 2,r 21,false,8)⟩,
   ⟨640, .base 0x03813b03, .LOAD (56,r 2,r 22,false,8), .LOAD (56,r 2,r 22,false,8)⟩,
   ⟨644, .base 0x04013b83, .LOAD (64,r 2,r 23,false,8), .LOAD (64,r 2,r 23,false,8)⟩,
   ⟨648, .base 0x04813c03, .LOAD (72,r 2,r 24,false,8), .LOAD (72,r 2,r 24,false,8)⟩,
   ⟨652, .base 0x05013c83, .LOAD (80,r 2,r 25,false,8), .LOAD (80,r 2,r 25,false,8)⟩,
   ⟨656, .base 0x05813d03, .LOAD (88,r 2,r 26,false,8), .LOAD (88,r 2,r 26,false,8)⟩,
   ⟨660, .base 0x06013d83, .LOAD (96,r 2,r 27,false,8), .LOAD (96,r 2,r 27,false,8)⟩,
   ⟨664, .base 0x0e010113, .ITYPE (224,r 2,r 2,.ADDI), .ITYPE (224,r 2,r 2,.ADDI)⟩,
   ⟨668, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | _ => IdxFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .DIV (y,x,d,u) => execute_DIV y x d u
  | .REM (y,x,d,u) => execute_REM y x d u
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

def executableExtent : Nat := 672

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
  | .Regidx 18 => s.regs.get? .x18
  | .Regidx 19 => s.regs.get? .x19
  | .Regidx 26 => s.regs.get? .x26
  | .Regidx 31 => s.regs.get? .x31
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

def siteAt (index : Fin 168) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 168) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 168) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 168) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 168) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)


/-- Physical VarintPut displacement in the linked core. -/
abbrev placement : MplexHeader.RISCV64.CallPlacement :=
  ⟨-29248, by decide +kernel, by decide +kernel⟩

end Libp2p.MplexEmit.RISCV64
