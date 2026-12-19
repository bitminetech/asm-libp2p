import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.CheckEvent

noncomputable section
set_option maxRecDepth 100000

set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xff010113, .ITYPE (4080,r 2,r 2,.ADDI), .ITYPE (4080,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x0005b783, .LOAD (0,r 11,r 15,false,8), .LOAD (0,r 11,r 15,false,8)⟩,
   ⟨12, .base 0x01000293, .ITYPE (16,r 0,r 5,.ADDI), .ITYPE (16,r 0,r 5,.ADDI)⟩,
   ⟨16, .base 0x4457e463, .BTYPE (1096,r 5,r 15,.BLTU), .BTYPE (1096,r 5,r 15,.BLTU)⟩,
   ⟨20, .base 0x00053683, .LOAD (0,r 10,r 13,false,8), .LOAD (0,r 10,r 13,false,8)⟩,
   ⟨24, .base 0x44d7e063, .BTYPE (1088,r 13,r 15,.BLTU), .BTYPE (1088,r 13,r 15,.BLTU)⟩,
   ⟨28, .base 0x01800293, .ITYPE (24,r 0,r 5,.ADDI), .ITYPE (24,r 0,r 5,.ADDI)⟩,
   ⟨32, .base 0x4256ec63, .BTYPE (1080,r 5,r 13,.BLTU), .BTYPE (1080,r 5,r 13,.BLTU)⟩,
   ⟨36, .base 0x0076f793, .ITYPE (7,r 13,r 15,.ANDI), .ITYPE (7,r 13,r 15,.ANDI)⟩,
   ⟨40, .base 0x42079863, .BTYPE (1072,r 0,r 15,.BNE), .BTYPE (1072,r 0,r 15,.BNE)⟩,
   ⟨44, .base 0x00853703, .LOAD (8,r 10,r 14,false,8), .LOAD (8,r 10,r 14,false,8)⟩,
   ⟨48, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨52, .base 0x00571863, .BTYPE (16,r 5,r 14,.BNE), .BTYPE (16,r 5,r 14,.BNE)⟩,
   ⟨56, .base 0x03800293, .ITYPE (56,r 0,r 5,.ADDI), .ITYPE (56,r 0,r 5,.ADDI)⟩,
   ⟨60, .base 0x4056ee63, .BTYPE (1052,r 5,r 13,.BLTU), .BTYPE (1052,r 5,r 13,.BLTU)⟩,
   ⟨64, .base 0x4280006f, .JAL (1064,r 0), .JAL (1064,r 0)⟩,
   ⟨68, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨72, .base 0x00571463, .BTYPE (8,r 5,r 14,.BNE), .BTYPE (8,r 5,r 14,.BNE)⟩,
   ⟨76, .base 0x4140006f, .JAL (1044,r 0), .JAL (1044,r 0)⟩,
   ⟨80, .base 0x00300293, .ITYPE (3,r 0,r 5,.ADDI), .ITYPE (3,r 0,r 5,.ADDI)⟩,
   ⟨84, .base 0x00571863, .BTYPE (16,r 5,r 14,.BNE), .BTYPE (16,r 5,r 14,.BNE)⟩,
   ⟨88, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨92, .base 0x3e56ee63, .BTYPE (1020,r 5,r 13,.BLTU), .BTYPE (1020,r 5,r 13,.BLTU)⟩,
   ⟨96, .base 0x4000006f, .JAL (1024,r 0), .JAL (1024,r 0)⟩,
   ⟨100, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨104, .base 0x02571663, .BTYPE (44,r 5,r 14,.BNE), .BTYPE (44,r 5,r 14,.BNE)⟩,
   ⟨108, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨112, .base 0x3e56e463, .BTYPE (1000,r 5,r 13,.BLTU), .BTYPE (1000,r 5,r 13,.BLTU)⟩,
   ⟨116, .base 0x01853783, .LOAD (24,r 10,r 15,false,8), .LOAD (24,r 10,r 15,false,8)⟩,
   ⟨120, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨124, .base 0x01029293, .SHIFTIOP (16,r 5,r 5,.SLLI), .SHIFTIOP (16,r 5,r 5,.SLLI)⟩,
   ⟨128, .base 0x00128293, .ITYPE (1,r 5,r 5,.ADDI), .ITYPE (1,r 5,r 5,.ADDI)⟩,
   ⟨132, .base 0x3c57fa63, .BTYPE (980,r 5,r 15,.BGEU), .BTYPE (980,r 5,r 15,.BGEU)⟩,
   ⟨136, .base 0xfe068813, .ITYPE (4064,r 13,r 16,.ADDI), .ITYPE (4064,r 13,r 16,.ADDI)⟩,
   ⟨140, .base 0x3cf86663, .BTYPE (972,r 15,r 16,.BLTU), .BTYPE (972,r 15,r 16,.BLTU)⟩,
   ⟨144, .base 0x3d00006f, .JAL (976,r 0), .JAL (976,r 0)⟩,
   ⟨148, .base 0x00500293, .ITYPE (5,r 0,r 5,.ADDI), .ITYPE (5,r 0,r 5,.ADDI)⟩,
   ⟨152, .base 0x00571863, .BTYPE (16,r 5,r 14,.BNE), .BTYPE (16,r 5,r 14,.BNE)⟩,
   ⟨156, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨160, .base 0x3a56ec63, .BTYPE (952,r 5,r 13,.BLTU), .BTYPE (952,r 5,r 13,.BLTU)⟩,
   ⟨164, .base 0x3bc0006f, .JAL (956,r 0), .JAL (956,r 0)⟩,
   ⟨168, .base 0x00600293, .ITYPE (6,r 0,r 5,.ADDI), .ITYPE (6,r 0,r 5,.ADDI)⟩,
   ⟨172, .base 0x00571863, .BTYPE (16,r 5,r 14,.BNE), .BTYPE (16,r 5,r 14,.BNE)⟩,
   ⟨176, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨180, .base 0x3a56e263, .BTYPE (932,r 5,r 13,.BLTU), .BTYPE (932,r 5,r 13,.BLTU)⟩,
   ⟨184, .base 0x3a80006f, .JAL (936,r 0), .JAL (936,r 0)⟩,
   ⟨188, .base 0x00700293, .ITYPE (7,r 0,r 5,.ADDI), .ITYPE (7,r 0,r 5,.ADDI)⟩,
   ⟨192, .base 0x02571a63, .BTYPE (52,r 5,r 14,.BNE), .BTYPE (52,r 5,r 14,.BNE)⟩,
   ⟨196, .base 0x08000293, .ITYPE (128,r 0,r 5,.ADDI), .ITYPE (128,r 0,r 5,.ADDI)⟩,
   ⟨200, .base 0x3856e863, .BTYPE (912,r 5,r 13,.BLTU), .BTYPE (912,r 5,r 13,.BLTU)⟩,
   ⟨204, .base 0x03853783, .LOAD (56,r 10,r 15,false,8), .LOAD (56,r 10,r 15,false,8)⟩,
   ⟨208, .base 0x03100293, .ITYPE (49,r 0,r 5,.ADDI), .ITYPE (49,r 0,r 5,.ADDI)⟩,
   ⟨212, .base 0x3857f263, .BTYPE (900,r 5,r 15,.BGEU), .BTYPE (900,r 5,r 15,.BGEU)⟩,
   ⟨216, .base 0x07053783, .LOAD (112,r 10,r 15,false,8), .LOAD (112,r 10,r 15,false,8)⟩,
   ⟨220, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨224, .base 0x3657fc63, .BTYPE (888,r 5,r 15,.BGEU), .BTYPE (888,r 5,r 15,.BGEU)⟩,
   ⟨228, .base 0x00078663, .BTYPE (12,r 0,r 15,.BEQ), .BTYPE (12,r 0,r 15,.BEQ)⟩,
   ⟨232, .base 0x5f063783, .LOAD (1520,r 12,r 15,false,8), .LOAD (1520,r 12,r 15,false,8)⟩,
   ⟨236, .base 0x36078663, .BTYPE (876,r 0,r 15,.BEQ), .BTYPE (876,r 0,r 15,.BEQ)⟩,
   ⟨240, .base 0x3780006f, .JAL (888,r 0), .JAL (888,r 0)⟩,
   ⟨244, .base 0x00800293, .ITYPE (8,r 0,r 5,.ADDI), .ITYPE (8,r 0,r 5,.ADDI)⟩,
   ⟨248, .base 0x00571463, .BTYPE (8,r 5,r 14,.BNE), .BTYPE (8,r 5,r 14,.BNE)⟩,
   ⟨252, .base 0x3640006f, .JAL (868,r 0), .JAL (868,r 0)⟩,
   ⟨256, .base 0x00900293, .ITYPE (9,r 0,r 5,.ADDI), .ITYPE (9,r 0,r 5,.ADDI)⟩,
   ⟨260, .base 0x06571a63, .BTYPE (116,r 5,r 14,.BNE), .BTYPE (116,r 5,r 14,.BNE)⟩,
   ⟨264, .base 0x02800293, .ITYPE (40,r 0,r 5,.ADDI), .ITYPE (40,r 0,r 5,.ADDI)⟩,
   ⟨268, .base 0x3456e663, .BTYPE (844,r 5,r 13,.BLTU), .BTYPE (844,r 5,r 13,.BLTU)⟩,
   ⟨272, .base 0x02053783, .LOAD (32,r 10,r 15,false,8), .LOAD (32,r 10,r 15,false,8)⟩,
   ⟨276, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨280, .base 0x3457e063, .BTYPE (832,r 5,r 15,.BLTU), .BTYPE (832,r 5,r 15,.BLTU)⟩,
   ⟨284, .base 0x00500293, .ITYPE (5,r 0,r 5,.ADDI), .ITYPE (5,r 0,r 5,.ADDI)⟩,
   ⟨288, .base 0x3257fc63, .BTYPE (824,r 5,r 15,.BGEU), .BTYPE (824,r 5,r 15,.BGEU)⟩,
   ⟨292, .base 0x02850893, .ITYPE (40,r 10,r 17,.ADDI), .ITYPE (40,r 10,r 17,.ADDI)⟩,
   ⟨296, .base 0xfd868813, .ITYPE (4056,r 13,r 16,.ADDI), .ITYPE (4056,r 13,r 16,.ADDI)⟩,
   ⟨300, .base 0x08800293, .ITYPE (136,r 0,r 5,.ADDI), .ITYPE (136,r 0,r 5,.ADDI)⟩,
   ⟨304, .base 0x32586463, .BTYPE (808,r 5,r 16,.BLTU), .BTYPE (808,r 5,r 16,.BLTU)⟩,
   ⟨308, .base 0x0008b703, .LOAD (0,r 17,r 14,false,8), .LOAD (0,r 17,r 14,false,8)⟩,
   ⟨312, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨316, .base 0x30576e63, .BTYPE (796,r 5,r 14,.BLTU), .BTYPE (796,r 5,r 14,.BLTU)⟩,
   ⟨320, .base 0x08100293, .ITYPE (129,r 0,r 5,.ADDI), .ITYPE (129,r 0,r 5,.ADDI)⟩,
   ⟨324, .base 0x30577a63, .BTYPE (788,r 5,r 14,.BGEU), .BTYPE (788,r 5,r 14,.BGEU)⟩,
   ⟨328, .base 0x00888593, .ITYPE (8,r 17,r 11,.ADDI), .ITYPE (8,r 17,r 11,.ADDI)⟩,
   ⟨332, .base 0x0005c603, .LOAD (0,r 11,r 12,true,1), .LOAD (0,r 11,r 12,true,1)⟩,
   ⟨336, .base 0x00a00293, .ITYPE (10,r 0,r 5,.ADDI), .ITYPE (10,r 0,r 5,.ADDI)⟩,
   ⟨340, .base 0x30560263, .BTYPE (772,r 5,r 12,.BEQ), .BTYPE (772,r 5,r 12,.BEQ)⟩,
   ⟨344, .base 0x00158593, .ITYPE (1,r 11,r 11,.ADDI), .ITYPE (1,r 11,r 11,.ADDI)⟩,
   ⟨348, .base 0xfff70713, .ITYPE (4095,r 14,r 14,.ADDI), .ITYPE (4095,r 14,r 14,.ADDI)⟩,
   ⟨352, .base 0xfe0716e3, .BTYPE (8172,r 0,r 14,.BNE), .BTYPE (8172,r 0,r 14,.BNE)⟩,
   ⟨356, .base 0x08888893, .ITYPE (136,r 17,r 17,.ADDI), .ITYPE (136,r 17,r 17,.ADDI)⟩,
   ⟨360, .base 0xf7880813, .ITYPE (3960,r 16,r 16,.ADDI), .ITYPE (3960,r 16,r 16,.ADDI)⟩,
   ⟨364, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨368, .base 0xfa079ee3, .BTYPE (8124,r 0,r 15,.BNE), .BTYPE (8124,r 0,r 15,.BNE)⟩,
   ⟨372, .base 0x2ec0006f, .JAL (748,r 0), .JAL (748,r 0)⟩,
   ⟨376, .base 0x00a00293, .ITYPE (10,r 0,r 5,.ADDI), .ITYPE (10,r 0,r 5,.ADDI)⟩,
   ⟨380, .base 0x00571e63, .BTYPE (28,r 5,r 14,.BNE), .BTYPE (28,r 5,r 14,.BNE)⟩,
   ⟨384, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨388, .base 0x2c56ea63, .BTYPE (724,r 5,r 13,.BLTU), .BTYPE (724,r 5,r 13,.BLTU)⟩,
   ⟨392, .base 0x01853783, .LOAD (24,r 10,r 15,false,8), .LOAD (24,r 10,r 15,false,8)⟩,
   ⟨396, .base 0xfe068813, .ITYPE (4064,r 13,r 16,.ADDI), .ITYPE (4064,r 13,r 16,.ADDI)⟩,
   ⟨400, .base 0x2cf86463, .BTYPE (712,r 15,r 16,.BLTU), .BTYPE (712,r 15,r 16,.BLTU)⟩,
   ⟨404, .base 0x2cc0006f, .JAL (716,r 0), .JAL (716,r 0)⟩,
   ⟨408, .base 0x00b00293, .ITYPE (11,r 0,r 5,.ADDI), .ITYPE (11,r 0,r 5,.ADDI)⟩,
   ⟨412, .base 0x00571463, .BTYPE (8,r 5,r 14,.BNE), .BTYPE (8,r 5,r 14,.BNE)⟩,
   ⟨416, .base 0x2c00006f, .JAL (704,r 0), .JAL (704,r 0)⟩,
   ⟨420, .base 0x00c00293, .ITYPE (12,r 0,r 5,.ADDI), .ITYPE (12,r 0,r 5,.ADDI)⟩,
   ⟨424, .base 0x00571463, .BTYPE (8,r 5,r 14,.BNE), .BTYPE (8,r 5,r 14,.BNE)⟩,
   ⟨428, .base 0x2b40006f, .JAL (692,r 0), .JAL (692,r 0)⟩,
   ⟨432, .base 0x00d00293, .ITYPE (13,r 0,r 5,.ADDI), .ITYPE (13,r 0,r 5,.ADDI)⟩,
   ⟨436, .base 0x02571263, .BTYPE (36,r 5,r 14,.BNE), .BTYPE (36,r 5,r 14,.BNE)⟩,
   ⟨440, .base 0x01053783, .LOAD (16,r 10,r 15,false,8), .LOAD (16,r 10,r 15,false,8)⟩,
   ⟨444, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨448, .base 0x2857ec63, .BTYPE (664,r 5,r 15,.BLTU), .BTYPE (664,r 5,r 15,.BLTU)⟩,
   ⟨452, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨456, .base 0x2857f863, .BTYPE (656,r 5,r 15,.BGEU), .BTYPE (656,r 5,r 15,.BGEU)⟩,
   ⟨460, .base 0xfe868813, .ITYPE (4072,r 13,r 16,.ADDI), .ITYPE (4072,r 13,r 16,.ADDI)⟩,
   ⟨464, .base 0x28f86463, .BTYPE (648,r 15,r 16,.BLTU), .BTYPE (648,r 15,r 16,.BLTU)⟩,
   ⟨468, .base 0x28c0006f, .JAL (652,r 0), .JAL (652,r 0)⟩,
   ⟨472, .base 0x00e00293, .ITYPE (14,r 0,r 5,.ADDI), .ITYPE (14,r 0,r 5,.ADDI)⟩,
   ⟨476, .base 0x02571263, .BTYPE (36,r 5,r 14,.BNE), .BTYPE (36,r 5,r 14,.BNE)⟩,
   ⟨480, .base 0x01053783, .LOAD (16,r 10,r 15,false,8), .LOAD (16,r 10,r 15,false,8)⟩,
   ⟨484, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨488, .base 0x2657e863, .BTYPE (624,r 5,r 15,.BLTU), .BTYPE (624,r 5,r 15,.BLTU)⟩,
   ⟨492, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨496, .base 0x2657f463, .BTYPE (616,r 5,r 15,.BGEU), .BTYPE (616,r 5,r 15,.BGEU)⟩,
   ⟨500, .base 0xfe868813, .ITYPE (4072,r 13,r 16,.ADDI), .ITYPE (4072,r 13,r 16,.ADDI)⟩,
   ⟨504, .base 0x26f86063, .BTYPE (608,r 15,r 16,.BLTU), .BTYPE (608,r 15,r 16,.BLTU)⟩,
   ⟨508, .base 0x2640006f, .JAL (612,r 0), .JAL (612,r 0)⟩,
   ⟨512, .base 0x00f00293, .ITYPE (15,r 0,r 5,.ADDI), .ITYPE (15,r 0,r 5,.ADDI)⟩,
   ⟨516, .base 0x04571c63, .BTYPE (88,r 5,r 14,.BNE), .BTYPE (88,r 5,r 14,.BNE)⟩,
   ⟨520, .base 0x04800293, .ITYPE (72,r 0,r 5,.ADDI), .ITYPE (72,r 0,r 5,.ADDI)⟩,
   ⟨524, .base 0x2456e663, .BTYPE (588,r 5,r 13,.BLTU), .BTYPE (588,r 5,r 13,.BLTU)⟩,
   ⟨528, .base 0x01053783, .LOAD (16,r 10,r 15,false,8), .LOAD (16,r 10,r 15,false,8)⟩,
   ⟨532, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨536, .base 0x2457e063, .BTYPE (576,r 5,r 15,.BLTU), .BTYPE (576,r 5,r 15,.BLTU)⟩,
   ⟨540, .base 0x02100293, .ITYPE (33,r 0,r 5,.ADDI), .ITYPE (33,r 0,r 5,.ADDI)⟩,
   ⟨544, .base 0x2257fc63, .BTYPE (568,r 5,r 15,.BGEU), .BTYPE (568,r 5,r 15,.BGEU)⟩,
   ⟨548, .base 0x03853783, .LOAD (56,r 10,r 15,false,8), .LOAD (56,r 10,r 15,false,8)⟩,
   ⟨552, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨556, .base 0x2257e663, .BTYPE (556,r 5,r 15,.BLTU), .BTYPE (556,r 5,r 15,.BLTU)⟩,
   ⟨560, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨564, .base 0x2257f263, .BTYPE (548,r 5,r 15,.BGEU), .BTYPE (548,r 5,r 15,.BGEU)⟩,
   ⟨568, .base 0xfb868813, .ITYPE (4024,r 13,r 16,.ADDI), .ITYPE (4024,r 13,r 16,.ADDI)⟩,
   ⟨572, .base 0x20f86e63, .BTYPE (540,r 15,r 16,.BLTU), .BTYPE (540,r 15,r 16,.BLTU)⟩,
   ⟨576, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨580, .base 0xff887813, .ITYPE (4088,r 16,r 16,.ANDI), .ITYPE (4088,r 16,r 16,.ANDI)⟩,
   ⟨584, .base 0x2b863883, .LOAD (696,r 12,r 17,false,8), .LOAD (696,r 12,r 17,false,8)⟩,
   ⟨588, .base 0x04053783, .LOAD (64,r 10,r 15,false,8), .LOAD (64,r 10,r 15,false,8)⟩,
   ⟨592, .base 0x20f8e463, .BTYPE (520,r 15,r 17,.BLTU), .BTYPE (520,r 15,r 17,.BLTU)⟩,
   ⟨596, .base 0x20f86263, .BTYPE (516,r 15,r 16,.BLTU), .BTYPE (516,r 15,r 16,.BLTU)⟩,
   ⟨600, .base 0x2080006f, .JAL (520,r 0), .JAL (520,r 0)⟩,
   ⟨604, .base 0x01000293, .ITYPE (16,r 0,r 5,.ADDI), .ITYPE (16,r 0,r 5,.ADDI)⟩,
   ⟨608, .base 0x02571263, .BTYPE (36,r 5,r 14,.BNE), .BTYPE (36,r 5,r 14,.BNE)⟩,
   ⟨612, .base 0x04000293, .ITYPE (64,r 0,r 5,.ADDI), .ITYPE (64,r 0,r 5,.ADDI)⟩,
   ⟨616, .base 0x1e56e863, .BTYPE (496,r 5,r 13,.BLTU), .BTYPE (496,r 5,r 13,.BLTU)⟩,
   ⟨620, .base 0x01853783, .LOAD (24,r 10,r 15,false,8), .LOAD (24,r 10,r 15,false,8)⟩,
   ⟨624, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨628, .base 0x1e57e263, .BTYPE (484,r 5,r 15,.BLTU), .BTYPE (484,r 5,r 15,.BLTU)⟩,
   ⟨632, .base 0x02100293, .ITYPE (33,r 0,r 5,.ADDI), .ITYPE (33,r 0,r 5,.ADDI)⟩,
   ⟨636, .base 0x1c57fe63, .BTYPE (476,r 5,r 15,.BGEU), .BTYPE (476,r 5,r 15,.BGEU)⟩,
   ⟨640, .base 0x1e00006f, .JAL (480,r 0), .JAL (480,r 0)⟩,
   ⟨644, .base 0x01100293, .ITYPE (17,r 0,r 5,.ADDI), .ITYPE (17,r 0,r 5,.ADDI)⟩,
   ⟨648, .base 0x02571263, .BTYPE (36,r 5,r 14,.BNE), .BTYPE (36,r 5,r 14,.BNE)⟩,
   ⟨652, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨656, .base 0x1c56e463, .BTYPE (456,r 5,r 13,.BLTU), .BTYPE (456,r 5,r 13,.BLTU)⟩,
   ⟨660, .base 0x01853783, .LOAD (24,r 10,r 15,false,8), .LOAD (24,r 10,r 15,false,8)⟩,
   ⟨664, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨668, .base 0x1a57ee63, .BTYPE (444,r 5,r 15,.BLTU), .BTYPE (444,r 5,r 15,.BLTU)⟩,
   ⟨672, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨676, .base 0x1a57fa63, .BTYPE (436,r 5,r 15,.BGEU), .BTYPE (436,r 5,r 15,.BGEU)⟩,
   ⟨680, .base 0x1b80006f, .JAL (440,r 0), .JAL (440,r 0)⟩,
   ⟨684, .base 0x01200293, .ITYPE (18,r 0,r 5,.ADDI), .ITYPE (18,r 0,r 5,.ADDI)⟩,
   ⟨688, .base 0x00571863, .BTYPE (16,r 5,r 14,.BNE), .BTYPE (16,r 5,r 14,.BNE)⟩,
   ⟨692, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨696, .base 0x1a56e063, .BTYPE (416,r 5,r 13,.BLTU), .BTYPE (416,r 5,r 13,.BLTU)⟩,
   ⟨700, .base 0x1a40006f, .JAL (420,r 0), .JAL (420,r 0)⟩,
   ⟨704, .base 0x01300293, .ITYPE (19,r 0,r 5,.ADDI), .ITYPE (19,r 0,r 5,.ADDI)⟩,
   ⟨708, .base 0x02571663, .BTYPE (44,r 5,r 14,.BNE), .BTYPE (44,r 5,r 14,.BNE)⟩,
   ⟨712, .base 0x0a000293, .ITYPE (160,r 0,r 5,.ADDI), .ITYPE (160,r 0,r 5,.ADDI)⟩,
   ⟨716, .base 0x1856e663, .BTYPE (396,r 5,r 13,.BLTU), .BTYPE (396,r 5,r 13,.BLTU)⟩,
   ⟨720, .base 0x01053783, .LOAD (16,r 10,r 15,false,8), .LOAD (16,r 10,r 15,false,8)⟩,
   ⟨724, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨728, .base 0x1857e063, .BTYPE (384,r 5,r 15,.BLTU), .BTYPE (384,r 5,r 15,.BLTU)⟩,
   ⟨732, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨736, .base 0x1657fc63, .BTYPE (376,r 5,r 15,.BGEU), .BTYPE (376,r 5,r 15,.BGEU)⟩,
   ⟨740, .base 0xf6068813, .ITYPE (3936,r 13,r 16,.ADDI), .ITYPE (3936,r 13,r 16,.ADDI)⟩,
   ⟨744, .base 0x16f86863, .BTYPE (368,r 15,r 16,.BLTU), .BTYPE (368,r 15,r 16,.BLTU)⟩,
   ⟨748, .base 0x1740006f, .JAL (372,r 0), .JAL (372,r 0)⟩,
   ⟨752, .base 0x01400293, .ITYPE (20,r 0,r 5,.ADDI), .ITYPE (20,r 0,r 5,.ADDI)⟩,
   ⟨756, .base 0x04571263, .BTYPE (68,r 5,r 14,.BNE), .BTYPE (68,r 5,r 14,.BNE)⟩,
   ⟨760, .base 0x02000293, .ITYPE (32,r 0,r 5,.ADDI), .ITYPE (32,r 0,r 5,.ADDI)⟩,
   ⟨764, .base 0x1456ee63, .BTYPE (348,r 5,r 13,.BLTU), .BTYPE (348,r 5,r 13,.BLTU)⟩,
   ⟨768, .base 0x01053783, .LOAD (16,r 10,r 15,false,8), .LOAD (16,r 10,r 15,false,8)⟩,
   ⟨772, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨776, .base 0x1457f863, .BTYPE (336,r 5,r 15,.BGEU), .BTYPE (336,r 5,r 15,.BGEU)⟩,
   ⟨780, .base 0x00078663, .BTYPE (12,r 0,r 15,.BEQ), .BTYPE (12,r 0,r 15,.BEQ)⟩,
   ⟨784, .base 0x4c063783, .LOAD (1216,r 12,r 15,false,8), .LOAD (1216,r 12,r 15,false,8)⟩,
   ⟨788, .base 0x14078263, .BTYPE (324,r 0,r 15,.BEQ), .BTYPE (324,r 0,r 15,.BEQ)⟩,
   ⟨792, .base 0x01853783, .LOAD (24,r 10,r 15,false,8), .LOAD (24,r 10,r 15,false,8)⟩,
   ⟨796, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨800, .base 0x1257ec63, .BTYPE (312,r 5,r 15,.BLTU), .BTYPE (312,r 5,r 15,.BLTU)⟩,
   ⟨804, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨808, .base 0x1257f863, .BTYPE (304,r 5,r 15,.BGEU), .BTYPE (304,r 5,r 15,.BGEU)⟩,
   ⟨812, .base 0xfe068813, .ITYPE (4064,r 13,r 16,.ADDI), .ITYPE (4064,r 13,r 16,.ADDI)⟩,
   ⟨816, .base 0x12f86463, .BTYPE (296,r 15,r 16,.BLTU), .BTYPE (296,r 15,r 16,.BLTU)⟩,
   ⟨820, .base 0x12c0006f, .JAL (300,r 0), .JAL (300,r 0)⟩,
   ⟨824, .base 0x01500293, .ITYPE (21,r 0,r 5,.ADDI), .ITYPE (21,r 0,r 5,.ADDI)⟩,
   ⟨828, .base 0x02571263, .BTYPE (36,r 5,r 14,.BNE), .BTYPE (36,r 5,r 14,.BNE)⟩,
   ⟨832, .base 0x01053783, .LOAD (16,r 10,r 15,false,8), .LOAD (16,r 10,r 15,false,8)⟩,
   ⟨836, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨840, .base 0x1057e863, .BTYPE (272,r 5,r 15,.BLTU), .BTYPE (272,r 5,r 15,.BLTU)⟩,
   ⟨844, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨848, .base 0x1057f463, .BTYPE (264,r 5,r 15,.BGEU), .BTYPE (264,r 5,r 15,.BGEU)⟩,
   ⟨852, .base 0xfe868813, .ITYPE (4072,r 13,r 16,.ADDI), .ITYPE (4072,r 13,r 16,.ADDI)⟩,
   ⟨856, .base 0x10f86063, .BTYPE (256,r 15,r 16,.BLTU), .BTYPE (256,r 15,r 16,.BLTU)⟩,
   ⟨860, .base 0x1040006f, .JAL (260,r 0), .JAL (260,r 0)⟩,
   ⟨864, .base 0x01600293, .ITYPE (22,r 0,r 5,.ADDI), .ITYPE (22,r 0,r 5,.ADDI)⟩,
   ⟨868, .base 0x06571663, .BTYPE (108,r 5,r 14,.BNE), .BTYPE (108,r 5,r 14,.BNE)⟩,
   ⟨872, .base 0x03800293, .ITYPE (56,r 0,r 5,.ADDI), .ITYPE (56,r 0,r 5,.ADDI)⟩,
   ⟨876, .base 0x0e56e663, .BTYPE (236,r 5,r 13,.BLTU), .BTYPE (236,r 5,r 13,.BLTU)⟩,
   ⟨880, .base 0x01853783, .LOAD (24,r 10,r 15,false,8), .LOAD (24,r 10,r 15,false,8)⟩,
   ⟨884, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨888, .base 0x0e57e063, .BTYPE (224,r 5,r 15,.BLTU), .BTYPE (224,r 5,r 15,.BLTU)⟩,
   ⟨892, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨896, .base 0x0c57fc63, .BTYPE (216,r 5,r 15,.BGEU), .BTYPE (216,r 5,r 15,.BGEU)⟩,
   ⟨900, .base 0xfc868813, .ITYPE (4040,r 13,r 16,.ADDI), .ITYPE (4040,r 13,r 16,.ADDI)⟩,
   ⟨904, .base 0x0cf86863, .BTYPE (208,r 15,r 16,.BLTU), .BTYPE (208,r 15,r 16,.BLTU)⟩,
   ⟨908, .base 0x2b063883, .LOAD (688,r 12,r 17,false,8), .LOAD (688,r 12,r 17,false,8)⟩,
   ⟨912, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨916, .base 0xff887813, .ITYPE (4088,r 16,r 16,.ANDI), .ITYPE (4088,r 16,r 16,.ANDI)⟩,
   ⟨920, .base 0x02053783, .LOAD (32,r 10,r 15,false,8), .LOAD (32,r 10,r 15,false,8)⟩,
   ⟨924, .base 0x0af8ee63, .BTYPE (188,r 15,r 17,.BLTU), .BTYPE (188,r 15,r 17,.BLTU)⟩,
   ⟨928, .base 0x0af86c63, .BTYPE (184,r 15,r 16,.BLTU), .BTYPE (184,r 15,r 16,.BLTU)⟩,
   ⟨932, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨936, .base 0xff887813, .ITYPE (4088,r 16,r 16,.ANDI), .ITYPE (4088,r 16,r 16,.ANDI)⟩,
   ⟨940, .base 0x02853783, .LOAD (40,r 10,r 15,false,8), .LOAD (40,r 10,r 15,false,8)⟩,
   ⟨944, .base 0x0af8e463, .BTYPE (168,r 15,r 17,.BLTU), .BTYPE (168,r 15,r 17,.BLTU)⟩,
   ⟨948, .base 0x0af86263, .BTYPE (164,r 15,r 16,.BLTU), .BTYPE (164,r 15,r 16,.BLTU)⟩,
   ⟨952, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨956, .base 0xff887813, .ITYPE (4088,r 16,r 16,.ANDI), .ITYPE (4088,r 16,r 16,.ANDI)⟩,
   ⟨960, .base 0x03053783, .LOAD (48,r 10,r 15,false,8), .LOAD (48,r 10,r 15,false,8)⟩,
   ⟨964, .base 0x08f8ea63, .BTYPE (148,r 15,r 17,.BLTU), .BTYPE (148,r 15,r 17,.BLTU)⟩,
   ⟨968, .base 0x08f86863, .BTYPE (144,r 15,r 16,.BLTU), .BTYPE (144,r 15,r 16,.BLTU)⟩,
   ⟨972, .base 0x0940006f, .JAL (148,r 0), .JAL (148,r 0)⟩,
   ⟨976, .base 0x01700293, .ITYPE (23,r 0,r 5,.ADDI), .ITYPE (23,r 0,r 5,.ADDI)⟩,
   ⟨980, .base 0x04571063, .BTYPE (64,r 5,r 14,.BNE), .BTYPE (64,r 5,r 14,.BNE)⟩,
   ⟨984, .base 0x02800293, .ITYPE (40,r 0,r 5,.ADDI), .ITYPE (40,r 0,r 5,.ADDI)⟩,
   ⟨988, .base 0x0656ee63, .BTYPE (124,r 5,r 13,.BLTU), .BTYPE (124,r 5,r 13,.BLTU)⟩,
   ⟨992, .base 0x01853783, .LOAD (24,r 10,r 15,false,8), .LOAD (24,r 10,r 15,false,8)⟩,
   ⟨996, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨1000, .base 0x0657e863, .BTYPE (112,r 5,r 15,.BLTU), .BTYPE (112,r 5,r 15,.BLTU)⟩,
   ⟨1004, .base 0x00300293, .ITYPE (3,r 0,r 5,.ADDI), .ITYPE (3,r 0,r 5,.ADDI)⟩,
   ⟨1008, .base 0x0657f463, .BTYPE (104,r 5,r 15,.BGEU), .BTYPE (104,r 5,r 15,.BGEU)⟩,
   ⟨1012, .base 0x02053783, .LOAD (32,r 10,r 15,false,8), .LOAD (32,r 10,r 15,false,8)⟩,
   ⟨1016, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨1020, .base 0x0457ee63, .BTYPE (92,r 5,r 15,.BLTU), .BTYPE (92,r 5,r 15,.BLTU)⟩,
   ⟨1024, .base 0x10100293, .ITYPE (257,r 0,r 5,.ADDI), .ITYPE (257,r 0,r 5,.ADDI)⟩,
   ⟨1028, .base 0x0457fa63, .BTYPE (84,r 5,r 15,.BGEU), .BTYPE (84,r 5,r 15,.BGEU)⟩,
   ⟨1032, .base 0xfd868813, .ITYPE (4056,r 13,r 16,.ADDI), .ITYPE (4056,r 13,r 16,.ADDI)⟩,
   ⟨1036, .base 0x04f86663, .BTYPE (76,r 15,r 16,.BLTU), .BTYPE (76,r 15,r 16,.BLTU)⟩,
   ⟨1040, .base 0x0500006f, .JAL (80,r 0), .JAL (80,r 0)⟩,
   ⟨1044, .base 0x01800293, .ITYPE (24,r 0,r 5,.ADDI), .ITYPE (24,r 0,r 5,.ADDI)⟩,
   ⟨1048, .base 0x04571063, .BTYPE (64,r 5,r 14,.BNE), .BTYPE (64,r 5,r 14,.BNE)⟩,
   ⟨1052, .base 0x04000293, .ITYPE (64,r 0,r 5,.ADDI), .ITYPE (64,r 0,r 5,.ADDI)⟩,
   ⟨1056, .base 0x0256ec63, .BTYPE (56,r 5,r 13,.BLTU), .BTYPE (56,r 5,r 13,.BLTU)⟩,
   ⟨1060, .base 0x5f063783, .LOAD (1520,r 12,r 15,false,8), .LOAD (1520,r 12,r 15,false,8)⟩,
   ⟨1064, .base 0x02078863, .BTYPE (48,r 0,r 15,.BEQ), .BTYPE (48,r 0,r 15,.BEQ)⟩,
   ⟨1068, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨1072, .base 0x01029293, .SHIFTIOP (16,r 5,r 5,.SLLI), .SHIFTIOP (16,r 5,r 5,.SLLI)⟩,
   ⟨1076, .base 0x04128293, .ITYPE (65,r 5,r 5,.ADDI), .ITYPE (65,r 5,r 5,.ADDI)⟩,
   ⟨1080, .base 0x0256f063, .BTYPE (32,r 5,r 13,.BGEU), .BTYPE (32,r 5,r 13,.BGEU)⟩,
   ⟨1084, .base 0x03853783, .LOAD (56,r 10,r 15,false,8), .LOAD (56,r 10,r 15,false,8)⟩,
   ⟨1088, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨1092, .base 0x01029293, .SHIFTIOP (16,r 5,r 5,.SLLI), .SHIFTIOP (16,r 5,r 5,.SLLI)⟩,
   ⟨1096, .base 0x0057f863, .BTYPE (16,r 5,r 15,.BGEU), .BTYPE (16,r 5,r 15,.BGEU)⟩,
   ⟨1100, .base 0xfc068813, .ITYPE (4032,r 13,r 16,.ADDI), .ITYPE (4032,r 13,r 16,.ADDI)⟩,
   ⟨1104, .base 0x00f86463, .BTYPE (8,r 15,r 16,.BLTU), .BTYPE (8,r 15,r 16,.BLTU)⟩,
   ⟨1108, .base 0x0140006f, .JAL (20,r 0), .JAL (20,r 0)⟩,
   ⟨1112, .base 0x00200513, .ITYPE (2,r 0,r 10,.ADDI), .ITYPE (2,r 0,r 10,.ADDI)⟩,
   ⟨1116, .base 0x0140006f, .JAL (20,r 0), .JAL (20,r 0)⟩,
   ⟨1120, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨1124, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨1128, .base 0x01850513, .ITYPE (24,r 10,r 10,.ADDI), .ITYPE (24,r 10,r 10,.ADDI)⟩,
   ⟨1132, .base 0x014000ef, .JAL (20,r 1), .JAL (20,r 1)⟩,
   ⟨1136, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨1140, .base 0x01010113, .ITYPE (16,r 2,r 2,.ADDI), .ITYPE (16,r 2,r 2,.ADDI)⟩,
   ⟨1144, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xff010113,0x00113423,0x0005b783,0x01000293,0x4457e463,0x00053683,0x44d7e063,0x01800293,0x4256ec63,0x0076f793,0x42079863,0x00853703,0x00100293,0x00571863,0x03800293,0x4056ee63,0x4280006f,0x00200293,0x00571463,0x4140006f,0x00300293,0x00571863,0x02000293,0x3e56ee63,0x4000006f,0x00400293,0x02571663,0x02000293,0x3e56e463,0x01853783,0x00100293,0x01029293,0x00128293,0x3c57fa63,0xfe068813,0x3cf86663,0x3d00006f,0x00500293,0x00571863,0x02000293,0x3a56ec63,0x3bc0006f,0x00600293,0x00571863,0x02000293,0x3a56e263,0x3a80006f,0x00700293,0x02571a63,0x08000293,0x3856e863,0x03853783,0x03100293,0x3857f263,0x07053783,0x00200293,0x3657fc63,0x00078663,0x5f063783,0x36078663,0x3780006f,0x00800293,0x00571463,0x3640006f,0x00900293,0x06571a63,0x02800293,0x3456e663,0x02053783,0x00100293,0x3457e063,0x00500293,0x3257fc63,0x02850893,0xfd868813,0x08800293,0x32586463,0x0008b703,0x00100293,0x30576e63,0x08100293,0x30577a63,0x00888593,0x0005c603,0x00a00293,0x30560263,0x00158593,0xfff70713,0xfe0716e3,0x08888893,0xf7880813,0xfff78793,0xfa079ee3,0x2ec0006f,0x00a00293,0x00571e63,0x02000293,0x2c56ea63,0x01853783,0xfe068813,0x2cf86463,0x2cc0006f,0x00b00293,0x00571463,0x2c00006f,0x00c00293,0x00571463,0x2b40006f,0x00d00293,0x02571263,0x01053783,0x00100293,0x2857ec63,0x10100293,0x2857f863,0xfe868813,0x28f86463,0x28c0006f,0x00e00293,0x02571263,0x01053783,0x00100293,0x2657e863,0x10100293,0x2657f463,0xfe868813,0x26f86063,0x2640006f,0x00f00293,0x04571c63,0x04800293,0x2456e663,0x01053783,0x00100293,0x2457e063,0x02100293,0x2257fc63,0x03853783,0x00100293,0x2257e663,0x10100293,0x2257f263,0xfb868813,0x20f86e63,0x40f80833,0xff887813,0x2b863883,0x04053783,0x20f8e463,0x20f86263,0x2080006f,0x01000293,0x02571263,0x04000293,0x1e56e863,0x01853783,0x00100293,0x1e57e263,0x02100293,0x1c57fe63,0x1e00006f,0x01100293,0x02571263,0x02000293,0x1c56e463,0x01853783,0x00100293,0x1a57ee63,0x00400293,0x1a57fa63,0x1b80006f,0x01200293,0x00571863,0x02000293,0x1a56e063,0x1a40006f,0x01300293,0x02571663,0x0a000293,0x1856e663,0x01053783,0x00100293,0x1857e063,0x10100293,0x1657fc63,0xf6068813,0x16f86863,0x1740006f,0x01400293,0x04571263,0x02000293,0x1456ee63,0x01053783,0x00400293,0x1457f863,0x00078663,0x4c063783,0x14078263,0x01853783,0x00100293,0x1257ec63,0x10100293,0x1257f863,0xfe068813,0x12f86463,0x12c0006f,0x01500293,0x02571263,0x01053783,0x00100293,0x1057e863,0x10100293,0x1057f463,0xfe868813,0x10f86063,0x1040006f,0x01600293,0x06571663,0x03800293,0x0e56e663,0x01853783,0x00100293,0x0e57e063,0x10100293,0x0c57fc63,0xfc868813,0x0cf86863,0x2b063883,0x40f80833,0xff887813,0x02053783,0x0af8ee63,0x0af86c63,0x40f80833,0xff887813,0x02853783,0x0af8e463,0x0af86263,0x40f80833,0xff887813,0x03053783,0x08f8ea63,0x08f86863,0x0940006f,0x01700293,0x04571063,0x02800293,0x0656ee63,0x01853783,0x00100293,0x0657e863,0x00300293,0x0657f463,0x02053783,0x00100293,0x0457ee63,0x10100293,0x0457fa63,0xfd868813,0x04f86663,0x0500006f,0x01800293,0x04571063,0x04000293,0x0256ec63,0x5f063783,0x02078863,0x00100293,0x01029293,0x04128293,0x0256f063,0x03853783,0x00100293,0x01029293,0x0057f863,0xfc068813,0x00f86463,0x0140006f,0x00200513,0x0140006f,0x00000513,0x00c0006f,0x01850513,0x014000ef,0x00813083,0x01010113,0x00008067]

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

def executableExtent : Nat := 1148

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

def siteAt (index : Fin 287) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 287) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 287) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 287) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 287) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.CheckEvent.RISCV64
