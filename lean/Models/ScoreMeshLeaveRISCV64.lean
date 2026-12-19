import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.ScoreMeshLeave

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.ScoreMeshLeave.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites0 : List Site :=
  [⟨0, .base 0xfd010113, .ITYPE (4048,r 2,r 2,.ADDI), .ITYPE (4048,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x02113423, .STORE (40,r 1,r 2,8), .STORE (40,r 1,r 2,8)⟩,
   ⟨8, .base 0x0006b283, .LOAD (0,r 13,r 5,false,8), .LOAD (0,r 13,r 5,false,8)⟩,
   ⟨12, .base 0x26028063, .BTYPE (608,r 0,r 5,.BEQ), .BTYPE (608,r 0,r 5,.BEQ)⟩,
   ⟨16, .base 0x0005b283, .LOAD (0,r 11,r 5,false,8), .LOAD (0,r 11,r 5,false,8)⟩,
   ⟨20, .base 0x24028c63, .BTYPE (600,r 0,r 5,.BEQ), .BTYPE (600,r 0,r 5,.BEQ)⟩,
   ⟨24, .base 0x0085b283, .LOAD (8,r 11,r 5,false,8), .LOAD (8,r 11,r 5,false,8)⟩,
   ⟨28, .base 0x0022f293, .ITYPE (2,r 5,r 5,.ANDI), .ITYPE (2,r 5,r 5,.ANDI)⟩,
   ⟨32, .base 0x24028663, .BTYPE (588,r 0,r 5,.BEQ), .BTYPE (588,r 0,r 5,.BEQ)⟩,
   ⟨36, .base 0x00053283, .LOAD (0,r 10,r 5,false,8), .LOAD (0,r 10,r 5,false,8)⟩,
   ⟨40, .base 0x0022f293, .ITYPE (2,r 5,r 5,.ANDI), .ITYPE (2,r 5,r 5,.ANDI)⟩,
   ⟨44, .base 0x24028063, .BTYPE (576,r 0,r 5,.BEQ), .BTYPE (576,r 0,r 5,.BEQ)⟩,
   ⟨48, .base 0x00063283, .LOAD (0,r 12,r 5,false,8), .LOAD (0,r 12,r 5,false,8)⟩,
   ⟨52, .base 0x00853303, .LOAD (8,r 10,r 6,false,8), .LOAD (8,r 10,r 6,false,8)⟩,
   ⟨56, .base 0x406282b3, .RTYPE (r 6,r 5,r 5,.SUB), .RTYPE (r 6,r 5,r 5,.SUB)⟩,
   ⟨60, .base 0x1985b303, .LOAD (408,r 11,r 6,false,8), .LOAD (408,r 11,r 6,false,8)⟩]

def sites1 : List Site :=
  [⟨64, .base 0x22537663, .BTYPE (556,r 5,r 6,.BGEU), .BTYPE (556,r 5,r 6,.BGEU)⟩,
   ⟨68, .base 0x02053703, .LOAD (32,r 10,r 14,false,8), .LOAD (32,r 10,r 14,false,8)⟩,
   ⟨72, .base 0x1885b683, .LOAD (392,r 11,r 13,false,8), .LOAD (392,r 11,r 13,false,8)⟩,
   ⟨76, .base 0x00171293, .SHIFTIOP (1,r 14,r 5,.SLLI), .SHIFTIOP (1,r 14,r 5,.SLLI)⟩,
   ⟨80, .base 0x00169313, .SHIFTIOP (1,r 13,r 6,.SLLI), .SHIFTIOP (1,r 13,r 6,.SLLI)⟩,
   ⟨84, .base 0x7ff00393, .ITYPE (2047,r 0,r 7,.ADDI), .ITYPE (2047,r 0,r 7,.ADDI)⟩,
   ⟨88, .base 0x03539393, .SHIFTIOP (53,r 7,r 7,.SLLI), .SHIFTIOP (53,r 7,r 7,.SLLI)⟩,
   ⟨92, .base 0x2053e463, .BTYPE (520,r 5,r 7,.BLTU), .BTYPE (520,r 5,r 7,.BLTU)⟩,
   ⟨96, .base 0x2063e263, .BTYPE (516,r 6,r 7,.BLTU), .BTYPE (516,r 6,r 7,.BLTU)⟩,
   ⟨100, .base 0x0062e3b3, .RTYPE (r 6,r 5,r 7,.OR), .RTYPE (r 6,r 5,r 7,.OR)⟩,
   ⟨104, .base 0x20038263, .BTYPE (516,r 0,r 7,.BEQ), .BTYPE (516,r 0,r 7,.BEQ)⟩,
   ⟨108, .base 0x00d74e33, .RTYPE (r 13,r 14,r 28,.XOR), .RTYPE (r 13,r 14,r 28,.XOR)⟩,
   ⟨112, .base 0x000e4c63, .BTYPE (24,r 0,r 28,.BLT), .BTYPE (24,r 0,r 28,.BLT)⟩,
   ⟨116, .base 0x00074663, .BTYPE (12,r 0,r 14,.BLT), .BTYPE (12,r 0,r 14,.BLT)⟩,
   ⟨120, .base 0x1ed77a63, .BTYPE (500,r 13,r 14,.BGEU), .BTYPE (500,r 13,r 14,.BGEU)⟩,
   ⟨124, .base 0x0100006f, .JAL (16,r 0), .JAL (16,r 0)⟩]

def sites2 : List Site :=
  [⟨128, .base 0x1ee6f663, .BTYPE (492,r 14,r 13,.BGEU), .BTYPE (492,r 14,r 13,.BGEU)⟩,
   ⟨132, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨136, .base 0x1e075263, .BTYPE (484,r 0,r 14,.BGE), .BTYPE (484,r 0,r 14,.BGE)⟩,
   ⟨140, .base 0x00a13c23, .STORE (24,r 10,r 2,8), .STORE (24,r 10,r 2,8)⟩,
   ⟨144, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨148, .base 0x03f29293, .SHIFTIOP (63,r 5,r 5,.SLLI), .SHIFTIOP (63,r 5,r 5,.SLLI)⟩,
   ⟨152, .base 0x00574733, .RTYPE (r 5,r 14,r 14,.XOR), .RTYPE (r 5,r 14,r 14,.XOR)⟩,
   ⟨156, .base 0x00000f93, .ITYPE (0,r 0,r 31,.ADDI), .ITYPE (0,r 0,r 31,.ADDI)⟩,
   ⟨160, .base 0x00000613, .ITYPE (0,r 0,r 12,.ADDI), .ITYPE (0,r 0,r 12,.ADDI)⟩,
   ⟨164, .base 0x00169293, .SHIFTIOP (1,r 13,r 5,.SLLI), .SHIFTIOP (1,r 13,r 5,.SLLI)⟩,
   ⟨168, .base 0x00171313, .SHIFTIOP (1,r 14,r 6,.SLLI), .SHIFTIOP (1,r 14,r 6,.SLLI)⟩,
   ⟨172, .base 0x0062f863, .BTYPE (16,r 6,r 5,.BGEU), .BTYPE (16,r 6,r 5,.BGEU)⟩,
   ⟨176, .base 0x00068293, .ITYPE (0,r 13,r 5,.ADDI), .ITYPE (0,r 13,r 5,.ADDI)⟩,
   ⟨180, .base 0x00070693, .ITYPE (0,r 14,r 13,.ADDI), .ITYPE (0,r 14,r 13,.ADDI)⟩,
   ⟨184, .base 0x00028713, .ITYPE (0,r 5,r 14,.ADDI), .ITYPE (0,r 5,r 14,.ADDI)⟩,
   ⟨188, .base 0x03f6de13, .SHIFTIOP (63,r 13,r 28,.SRLI), .SHIFTIOP (63,r 13,r 28,.SRLI)⟩]

def sites3 : List Site :=
  [⟨192, .base 0x00e6c3b3, .RTYPE (r 14,r 13,r 7,.XOR), .RTYPE (r 14,r 13,r 7,.XOR)⟩,
   ⟨196, .base 0x03f3d393, .SHIFTIOP (63,r 7,r 7,.SRLI), .SHIFTIOP (63,r 7,r 7,.SRLI)⟩,
   ⟨200, .base 0x00169793, .SHIFTIOP (1,r 13,r 15,.SLLI), .SHIFTIOP (1,r 13,r 15,.SLLI)⟩,
   ⟨204, .base 0x0357d793, .SHIFTIOP (53,r 15,r 15,.SRLI), .SHIFTIOP (53,r 15,r 15,.SRLI)⟩,
   ⟨208, .base 0x00171813, .SHIFTIOP (1,r 14,r 16,.SLLI), .SHIFTIOP (1,r 14,r 16,.SLLI)⟩,
   ⟨212, .base 0x03585813, .SHIFTIOP (53,r 16,r 16,.SRLI), .SHIFTIOP (53,r 16,r 16,.SRLI)⟩,
   ⟨216, .base 0x00c69313, .SHIFTIOP (12,r 13,r 6,.SLLI), .SHIFTIOP (12,r 13,r 6,.SLLI)⟩,
   ⟨220, .base 0x00c35313, .SHIFTIOP (12,r 6,r 6,.SRLI), .SHIFTIOP (12,r 6,r 6,.SRLI)⟩,
   ⟨224, .base 0x00c71893, .SHIFTIOP (12,r 14,r 17,.SLLI), .SHIFTIOP (12,r 14,r 17,.SLLI)⟩,
   ⟨228, .base 0x00c8d893, .SHIFTIOP (12,r 17,r 17,.SRLI), .SHIFTIOP (12,r 17,r 17,.SRLI)⟩,
   ⟨232, .base 0x7ff00293, .ITYPE (2047,r 0,r 5,.ADDI), .ITYPE (2047,r 0,r 5,.ADDI)⟩,
   ⟨236, .base 0x0e578c63, .BTYPE (248,r 5,r 15,.BEQ), .BTYPE (248,r 5,r 15,.BEQ)⟩,
   ⟨240, .base 0x00100293, .ITYPE (1,r 0,r 5,.ADDI), .ITYPE (1,r 0,r 5,.ADDI)⟩,
   ⟨244, .base 0x03429293, .SHIFTIOP (52,r 5,r 5,.SLLI), .SHIFTIOP (52,r 5,r 5,.SLLI)⟩,
   ⟨248, .base 0x00078663, .BTYPE (12,r 0,r 15,.BEQ), .BTYPE (12,r 0,r 15,.BEQ)⟩,
   ⟨252, .base 0x00536333, .RTYPE (r 5,r 6,r 6,.OR), .RTYPE (r 5,r 6,r 6,.OR)⟩]

def sites4 : List Site :=
  [⟨256, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨260, .base 0x00100793, .ITYPE (1,r 0,r 15,.ADDI), .ITYPE (1,r 0,r 15,.ADDI)⟩,
   ⟨264, .base 0x00080663, .BTYPE (12,r 0,r 16,.BEQ), .BTYPE (12,r 0,r 16,.BEQ)⟩,
   ⟨268, .base 0x0058e8b3, .RTYPE (r 5,r 17,r 17,.OR), .RTYPE (r 5,r 17,r 17,.OR)⟩,
   ⟨272, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨276, .base 0x00100813, .ITYPE (1,r 0,r 16,.ADDI), .ITYPE (1,r 0,r 16,.ADDI)⟩,
   ⟨280, .base 0x00331313, .SHIFTIOP (3,r 6,r 6,.SLLI), .SHIFTIOP (3,r 6,r 6,.SLLI)⟩,
   ⟨284, .base 0x00389893, .SHIFTIOP (3,r 17,r 17,.SLLI), .SHIFTIOP (3,r 17,r 17,.SLLI)⟩,
   ⟨288, .base 0x410782b3, .RTYPE (r 16,r 15,r 5,.SUB), .RTYPE (r 16,r 15,r 5,.SUB)⟩,
   ⟨292, .base 0x02028463, .BTYPE (40,r 0,r 5,.BEQ), .BTYPE (40,r 0,r 5,.BEQ)⟩,
   ⟨296, .base 0x04000e93, .ITYPE (64,r 0,r 29,.ADDI), .ITYPE (64,r 0,r 29,.ADDI)⟩,
   ⟨300, .base 0x01d2fe63, .BTYPE (28,r 29,r 5,.BGEU), .BTYPE (28,r 29,r 5,.BGEU)⟩,
   ⟨304, .base 0x405e8eb3, .RTYPE (r 5,r 29,r 29,.SUB), .RTYPE (r 5,r 29,r 29,.SUB)⟩,
   ⟨308, .base 0x01d89eb3, .RTYPE (r 29,r 17,r 29,.SLL), .RTYPE (r 29,r 17,r 29,.SLL)⟩,
   ⟨312, .base 0x01d03eb3, .RTYPE (r 29,r 0,r 29,.SLTU), .RTYPE (r 29,r 0,r 29,.SLTU)⟩,
   ⟨316, .base 0x0058d8b3, .RTYPE (r 5,r 17,r 17,.SRL), .RTYPE (r 5,r 17,r 17,.SRL)⟩]

def sites5 : List Site :=
  [⟨320, .base 0x01d8e8b3, .RTYPE (r 29,r 17,r 17,.OR), .RTYPE (r 29,r 17,r 17,.OR)⟩,
   ⟨324, .base 0x0080006f, .JAL (8,r 0), .JAL (8,r 0)⟩,
   ⟨328, .base 0x011038b3, .RTYPE (r 17,r 0,r 17,.SLTU), .RTYPE (r 17,r 0,r 17,.SLTU)⟩,
   ⟨332, .base 0x02039263, .BTYPE (36,r 0,r 7,.BNE), .BTYPE (36,r 0,r 7,.BNE)⟩,
   ⟨336, .base 0x01130333, .RTYPE (r 17,r 6,r 6,.ADD), .RTYPE (r 17,r 6,r 6,.ADD)⟩,
   ⟨340, .base 0x03835293, .SHIFTIOP (56,r 6,r 5,.SRLI), .SHIFTIOP (56,r 6,r 5,.SRLI)⟩,
   ⟨344, .base 0x04028263, .BTYPE (68,r 0,r 5,.BEQ), .BTYPE (68,r 0,r 5,.BEQ)⟩,
   ⟨348, .base 0x00137293, .ITYPE (1,r 6,r 5,.ANDI), .ITYPE (1,r 6,r 5,.ANDI)⟩,
   ⟨352, .base 0x00135313, .SHIFTIOP (1,r 6,r 6,.SRLI), .SHIFTIOP (1,r 6,r 6,.SRLI)⟩,
   ⟨356, .base 0x00536333, .RTYPE (r 5,r 6,r 6,.OR), .RTYPE (r 5,r 6,r 6,.OR)⟩,
   ⟨360, .base 0x00178793, .ITYPE (1,r 15,r 15,.ADDI), .ITYPE (1,r 15,r 15,.ADDI)⟩,
   ⟨364, .base 0x0300006f, .JAL (48,r 0), .JAL (48,r 0)⟩,
   ⟨368, .base 0x41130333, .RTYPE (r 17,r 6,r 6,.SUB), .RTYPE (r 17,r 6,r 6,.SUB)⟩,
   ⟨372, .base 0x02030063, .BTYPE (32,r 0,r 6,.BEQ), .BTYPE (32,r 0,r 6,.BEQ)⟩,
   ⟨376, .base 0x00100e93, .ITYPE (1,r 0,r 29,.ADDI), .ITYPE (1,r 0,r 29,.ADDI)⟩,
   ⟨380, .base 0x03d78063, .BTYPE (32,r 29,r 15,.BEQ), .BTYPE (32,r 29,r 15,.BEQ)⟩]

def sites6 : List Site :=
  [⟨384, .base 0x03735293, .SHIFTIOP (55,r 6,r 5,.SRLI), .SHIFTIOP (55,r 6,r 5,.SRLI)⟩,
   ⟨388, .base 0x00029c63, .BTYPE (24,r 0,r 5,.BNE), .BTYPE (24,r 0,r 5,.BNE)⟩,
   ⟨392, .base 0x00131313, .SHIFTIOP (1,r 6,r 6,.SLLI), .SHIFTIOP (1,r 6,r 6,.SLLI)⟩,
   ⟨396, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨400, .base 0xfedff06f, .JAL (2097132,r 0), .JAL (2097132,r 0)⟩,
   ⟨404, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨408, .base 0x08c0006f, .JAL (140,r 0), .JAL (140,r 0)⟩,
   ⟨412, .base 0x00737293, .ITYPE (7,r 6,r 5,.ANDI), .ITYPE (7,r 6,r 5,.ANDI)⟩,
   ⟨416, .base 0x00503633, .RTYPE (r 5,r 0,r 12,.SLTU), .RTYPE (r 5,r 0,r 12,.SLTU)⟩,
   ⟨420, .base 0x00335293, .SHIFTIOP (3,r 6,r 5,.SRLI), .SHIFTIOP (3,r 6,r 5,.SRLI)⟩,
   ⟨424, .base 0x0012f293, .ITYPE (1,r 5,r 5,.ANDI), .ITYPE (1,r 5,r 5,.ANDI)⟩,
   ⟨428, .base 0x00330313, .ITYPE (3,r 6,r 6,.ADDI), .ITYPE (3,r 6,r 6,.ADDI)⟩,
   ⟨432, .base 0x00530333, .RTYPE (r 5,r 6,r 6,.ADD), .RTYPE (r 5,r 6,r 6,.ADD)⟩,
   ⟨436, .base 0x00335313, .SHIFTIOP (3,r 6,r 6,.SRLI), .SHIFTIOP (3,r 6,r 6,.SRLI)⟩,
   ⟨440, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨444, .base 0x03479793, .SHIFTIOP (52,r 15,r 15,.SLLI), .SHIFTIOP (52,r 15,r 15,.SLLI)⟩]

def sites7 : List Site :=
  [⟨448, .base 0x006786b3, .RTYPE (r 6,r 15,r 13,.ADD), .RTYPE (r 6,r 15,r 13,.ADD)⟩,
   ⟨452, .base 0x7ff00293, .ITYPE (2047,r 0,r 5,.ADDI), .ITYPE (2047,r 0,r 5,.ADDI)⟩,
   ⟨456, .base 0x03429293, .SHIFTIOP (52,r 5,r 5,.SLLI), .SHIFTIOP (52,r 5,r 5,.SLLI)⟩,
   ⟨460, .base 0x0056e663, .BTYPE (12,r 5,r 13,.BLTU), .BTYPE (12,r 5,r 13,.BLTU)⟩,
   ⟨464, .base 0x00028693, .ITYPE (0,r 5,r 13,.ADDI), .ITYPE (0,r 5,r 13,.ADDI)⟩,
   ⟨468, .base 0x00500613, .ITYPE (5,r 0,r 12,.ADDI), .ITYPE (5,r 0,r 12,.ADDI)⟩,
   ⟨472, .base 0x03fe1e13, .SHIFTIOP (63,r 28,r 28,.SLLI), .SHIFTIOP (63,r 28,r 28,.SLLI)⟩,
   ⟨476, .base 0x01c6e6b3, .RTYPE (r 28,r 13,r 13,.OR), .RTYPE (r 28,r 13,r 13,.OR)⟩,
   ⟨480, .base 0x0440006f, .JAL (68,r 0), .JAL (68,r 0)⟩,
   ⟨484, .base 0x00031a63, .BTYPE (20,r 0,r 6,.BNE), .BTYPE (20,r 0,r 6,.BNE)⟩,
   ⟨488, .base 0x02581e63, .BTYPE (60,r 5,r 16,.BNE), .BTYPE (60,r 5,r 16,.BNE)⟩,
   ⟨492, .base 0x02038c63, .BTYPE (56,r 0,r 7,.BEQ), .BTYPE (56,r 0,r 7,.BEQ)⟩,
   ⟨496, .base 0x01000613, .ITYPE (16,r 0,r 12,.ADDI), .ITYPE (16,r 0,r 12,.ADDI)⟩,
   ⟨500, .base 0x0200006f, .JAL (32,r 0), .JAL (32,r 0)⟩,
   ⟨504, .base 0x03335e93, .SHIFTIOP (51,r 6,r 29,.SRLI), .SHIFTIOP (51,r 6,r 29,.SRLI)⟩,
   ⟨508, .base 0x000e8a63, .BTYPE (20,r 0,r 29,.BEQ), .BTYPE (20,r 0,r 29,.BEQ)⟩]

def sites8 : List Site :=
  [⟨512, .base 0x00581a63, .BTYPE (20,r 5,r 16,.BNE), .BTYPE (20,r 5,r 16,.BNE)⟩,
   ⟨516, .base 0x00088863, .BTYPE (16,r 0,r 17,.BEQ), .BTYPE (16,r 0,r 17,.BEQ)⟩,
   ⟨520, .base 0x0338de93, .SHIFTIOP (51,r 17,r 29,.SRLI), .SHIFTIOP (51,r 17,r 29,.SRLI)⟩,
   ⟨524, .base 0x000e9463, .BTYPE (8,r 0,r 29,.BNE), .BTYPE (8,r 0,r 29,.BNE)⟩,
   ⟨528, .base 0x01000613, .ITYPE (16,r 0,r 12,.ADDI), .ITYPE (16,r 0,r 12,.ADDI)⟩,
   ⟨532, .base 0x7ff00693, .ITYPE (2047,r 0,r 13,.ADDI), .ITYPE (2047,r 0,r 13,.ADDI)⟩,
   ⟨536, .base 0x00169693, .SHIFTIOP (1,r 13,r 13,.SLLI), .SHIFTIOP (1,r 13,r 13,.SLLI)⟩,
   ⟨540, .base 0x0016e693, .ITYPE (1,r 13,r 13,.ORI), .ITYPE (1,r 13,r 13,.ORI)⟩,
   ⟨544, .base 0x03369693, .SHIFTIOP (51,r 13,r 13,.SLLI), .SHIFTIOP (51,r 13,r 13,.SLLI)⟩,
   ⟨548, .base 0x00162073, .CSRReg (1,r 12,r 0,.CSRRS), .CSRReg (1,r 12,r 0,.CSRRS)⟩,
   ⟨552, .base 0x020f9a63, .BTYPE (52,r 0,r 31,.BNE), .BTYPE (52,r 0,r 31,.BNE)⟩,
   ⟨556, .base 0x00d13023, .STORE (0,r 13,r 2,8), .STORE (0,r 13,r 2,8)⟩,
   ⟨560, .base 0x00d13423, .STORE (8,r 13,r 2,8), .STORE (8,r 13,r 2,8)⟩,
   ⟨564, .base 0x00013823, .STORE (16,r 0,r 2,8), .STORE (16,r 0,r 2,8)⟩,
   ⟨568, .base 0x00010513, .ITYPE (0,r 2,r 10,.ADDI), .ITYPE (0,r 2,r 10,.ADDI)⟩,
   ⟨572, .base 0x00810593, .ITYPE (8,r 2,r 11,.ADDI), .ITYPE (8,r 2,r 11,.ADDI)⟩]

def sites9 : List Site :=
  [⟨576, .base 0x01010613, .ITYPE (16,r 2,r 12,.ADDI), .ITYPE (16,r 2,r 12,.ADDI)⟩,
   ⟨580, .base 0x98cfd0ef, .JAL (2085260,r 1), .JAL (2085260,r 1)⟩,
   ⟨584, .base 0x01813503, .LOAD (24,r 2,r 10,false,8), .LOAD (24,r 2,r 10,false,8)⟩,
   ⟨588, .base 0x00013683, .LOAD (0,r 2,r 13,false,8), .LOAD (0,r 2,r 13,false,8)⟩,
   ⟨592, .base 0x02853703, .LOAD (40,r 10,r 14,false,8), .LOAD (40,r 10,r 14,false,8)⟩,
   ⟨596, .base 0x00100f93, .ITYPE (1,r 0,r 31,.ADDI), .ITYPE (1,r 0,r 31,.ADDI)⟩,
   ⟨600, .base 0xe49ff06f, .JAL (2096712,r 0), .JAL (2096712,r 0)⟩,
   ⟨604, .base 0x02d53423, .STORE (40,r 13,r 10,8), .STORE (40,r 13,r 10,8)⟩,
   ⟨608, .base 0x00c0006f, .JAL (12,r 0), .JAL (12,r 0)⟩,
   ⟨612, .base 0x01000613, .ITYPE (16,r 0,r 12,.ADDI), .ITYPE (16,r 0,r 12,.ADDI)⟩,
   ⟨616, .base 0x00162073, .CSRReg (1,r 12,r 0,.CSRRS), .CSRReg (1,r 12,r 0,.CSRRS)⟩,
   ⟨620, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨624, .base 0x02813083, .LOAD (40,r 2,r 1,false,8), .LOAD (40,r 2,r 1,false,8)⟩,
   ⟨628, .base 0x03010113, .ITYPE (48,r 2,r 2,.ADDI), .ITYPE (48,r 2,r 2,.ADDI)⟩,
   ⟨632, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def sites : List Site := sites0 ++ (sites1 ++ (sites2 ++ (sites3 ++ (sites4 ++ (sites5 ++ (sites6 ++ (sites7 ++ (sites8 ++ (sites9)))))))))

def words : List (BitVec 32) :=
  [0xfd010113, 0x02113423, 0x0006b283, 0x26028063, 0x0005b283, 0x24028c63, 0x0085b283, 0x0022f293,
   0x24028663, 0x00053283, 0x0022f293, 0x24028063, 0x00063283, 0x00853303, 0x406282b3, 0x1985b303,
   0x22537663, 0x02053703, 0x1885b683, 0x00171293, 0x00169313, 0x7ff00393, 0x03539393, 0x2053e463,
   0x2063e263, 0x0062e3b3, 0x20038263, 0x00d74e33, 0x000e4c63, 0x00074663, 0x1ed77a63, 0x0100006f,
   0x1ee6f663, 0x0080006f, 0x1e075263, 0x00a13c23, 0x00100293, 0x03f29293, 0x00574733, 0x00000f93,
   0x00000613, 0x00169293, 0x00171313, 0x0062f863, 0x00068293, 0x00070693, 0x00028713, 0x03f6de13,
   0x00e6c3b3, 0x03f3d393, 0x00169793, 0x0357d793, 0x00171813, 0x03585813, 0x00c69313, 0x00c35313,
   0x00c71893, 0x00c8d893, 0x7ff00293, 0x0e578c63, 0x00100293, 0x03429293, 0x00078663, 0x00536333,
   0x0080006f, 0x00100793, 0x00080663, 0x0058e8b3, 0x0080006f, 0x00100813, 0x00331313, 0x00389893,
   0x410782b3, 0x02028463, 0x04000e93, 0x01d2fe63, 0x405e8eb3, 0x01d89eb3, 0x01d03eb3, 0x0058d8b3,
   0x01d8e8b3, 0x0080006f, 0x011038b3, 0x02039263, 0x01130333, 0x03835293, 0x04028263, 0x00137293,
   0x00135313, 0x00536333, 0x00178793, 0x0300006f, 0x41130333, 0x02030063, 0x00100e93, 0x03d78063,
   0x03735293, 0x00029c63, 0x00131313, 0xfff78793, 0xfedff06f, 0x00000693, 0x08c0006f, 0x00737293,
   0x00503633, 0x00335293, 0x0012f293, 0x00330313, 0x00530333, 0x00335313, 0xfff78793, 0x03479793,
   0x006786b3, 0x7ff00293, 0x03429293, 0x0056e663, 0x00028693, 0x00500613, 0x03fe1e13, 0x01c6e6b3,
   0x0440006f, 0x00031a63, 0x02581e63, 0x02038c63, 0x01000613, 0x0200006f, 0x03335e93, 0x000e8a63,
   0x00581a63, 0x00088863, 0x0338de93, 0x000e9463, 0x01000613, 0x7ff00693, 0x00169693, 0x0016e693,
   0x03369693, 0x00162073, 0x020f9a63, 0x00d13023, 0x00d13423, 0x00013823, 0x00010513, 0x00810593,
   0x01010613, 0x98cfd0ef, 0x01813503, 0x00013683, 0x02853703, 0x00100f93, 0xe49ff06f, 0x02d53423,
   0x00c0006f, 0x01000613, 0x00162073, 0x00000513, 0x02813083, 0x03010113, 0x00008067]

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

def executableExtent : Nat := 636

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 13 => s.regs.get? .x13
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

def siteAt (index : Fin 159) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 159) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 159) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 159) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 159) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.ScoreMeshLeave.RISCV64
