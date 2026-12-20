import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.YamuxFrame

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf0010113, .ITYPE (3840,r 2,r 2,.ADDI), .ITYPE (3840,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,r 10,r 2,8), .STORE (16,r 10,r 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,r 12,r 2,8), .STORE (24,r 12,r 2,8)⟩,
   ⟨16, .base 0x02d13023, .STORE (32,r 13,r 2,8), .STORE (32,r 13,r 2,8)⟩,
   ⟨20, .base 0x02b13c23, .STORE (56,r 11,r 2,8), .STORE (56,r 11,r 2,8)⟩,
   ⟨24, .base 0x0005b703, .LOAD (0,r 11,r 14,false,8), .LOAD (0,r 11,r 14,false,8)⟩,
   ⟨28, .base 0x02e13823, .STORE (48,r 14,r 2,8), .STORE (48,r 14,r 2,8)⟩,
   ⟨32, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨36, .base 0x59873883, .LOAD (1432,r 14,r 17,false,8), .LOAD (1432,r 14,r 17,false,8)⟩,
   ⟨40, .base 0x00088793, .ITYPE (0,r 17,r 15,.ADDI), .ITYPE (0,r 17,r 15,.ADDI)⟩,
   ⟨44, .base 0x0ff7f793, .ITYPE (255,r 15,r 15,.ANDI), .ITYPE (255,r 15,r 15,.ANDI)⟩,
   ⟨48, .base 0x3a079263, .BTYPE (932,r 0,r 15,.BNE), .BTYPE (932,r 0,r 15,.BNE)⟩,
   ⟨52, .base 0x00088793, .ITYPE (0,r 17,r 15,.ADDI), .ITYPE (0,r 17,r 15,.ADDI)⟩,
   ⟨56, .base 0x0087d793, .SHIFTIOP (8,r 15,r 15,.SRLI), .SHIFTIOP (8,r 15,r 15,.SRLI)⟩,
   ⟨60, .base 0x0ff7f793, .ITYPE (255,r 15,r 15,.ANDI), .ITYPE (255,r 15,r 15,.ANDI)⟩,
   ⟨64, .base 0x06f13423, .STORE (104,r 15,r 2,8), .STORE (104,r 15,r 2,8)⟩,
   ⟨68, .base 0x00088793, .ITYPE (0,r 17,r 15,.ADDI), .ITYPE (0,r 17,r 15,.ADDI)⟩,
   ⟨72, .base 0x0107d793, .SHIFTIOP (16,r 15,r 15,.SRLI), .SHIFTIOP (16,r 15,r 15,.SRLI)⟩,
   ⟨76, .base 0x0ff7f793, .ITYPE (255,r 15,r 15,.ANDI), .ITYPE (255,r 15,r 15,.ANDI)⟩,
   ⟨80, .base 0x00879793, .SHIFTIOP (8,r 15,r 15,.SLLI), .SHIFTIOP (8,r 15,r 15,.SLLI)⟩,
   ⟨84, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨88, .base 0x01885813, .SHIFTIOP (24,r 16,r 16,.SRLI), .SHIFTIOP (24,r 16,r 16,.SRLI)⟩,
   ⟨92, .base 0x0ff87813, .ITYPE (255,r 16,r 16,.ANDI), .ITYPE (255,r 16,r 16,.ANDI)⟩,
   ⟨96, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨100, .base 0x06f13823, .STORE (112,r 15,r 2,8), .STORE (112,r 15,r 2,8)⟩,
   ⟨104, .base 0x00088793, .ITYPE (0,r 17,r 15,.ADDI), .ITYPE (0,r 17,r 15,.ADDI)⟩,
   ⟨108, .base 0x0207d793, .SHIFTIOP (32,r 15,r 15,.SRLI), .SHIFTIOP (32,r 15,r 15,.SRLI)⟩,
   ⟨112, .base 0x0ff7f793, .ITYPE (255,r 15,r 15,.ANDI), .ITYPE (255,r 15,r 15,.ANDI)⟩,
   ⟨116, .base 0x00879793, .SHIFTIOP (8,r 15,r 15,.SLLI), .SHIFTIOP (8,r 15,r 15,.SLLI)⟩,
   ⟨120, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨124, .base 0x02885813, .SHIFTIOP (40,r 16,r 16,.SRLI), .SHIFTIOP (40,r 16,r 16,.SRLI)⟩,
   ⟨128, .base 0x0ff87813, .ITYPE (255,r 16,r 16,.ANDI), .ITYPE (255,r 16,r 16,.ANDI)⟩,
   ⟨132, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨136, .base 0x00879793, .SHIFTIOP (8,r 15,r 15,.SLLI), .SHIFTIOP (8,r 15,r 15,.SLLI)⟩,
   ⟨140, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨144, .base 0x03085813, .SHIFTIOP (48,r 16,r 16,.SRLI), .SHIFTIOP (48,r 16,r 16,.SRLI)⟩,
   ⟨148, .base 0x0ff87813, .ITYPE (255,r 16,r 16,.ANDI), .ITYPE (255,r 16,r 16,.ANDI)⟩,
   ⟨152, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨156, .base 0x00879793, .SHIFTIOP (8,r 15,r 15,.SLLI), .SHIFTIOP (8,r 15,r 15,.SLLI)⟩,
   ⟨160, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨164, .base 0x03885813, .SHIFTIOP (56,r 16,r 16,.SRLI), .SHIFTIOP (56,r 16,r 16,.SRLI)⟩,
   ⟨168, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨172, .base 0x04f13423, .STORE (72,r 15,r 2,8), .STORE (72,r 15,r 2,8)⟩,
   ⟨176, .base 0x5a073883, .LOAD (1440,r 14,r 17,false,8), .LOAD (1440,r 14,r 17,false,8)⟩,
   ⟨180, .base 0x00088793, .ITYPE (0,r 17,r 15,.ADDI), .ITYPE (0,r 17,r 15,.ADDI)⟩,
   ⟨184, .base 0x0ff7f793, .ITYPE (255,r 15,r 15,.ANDI), .ITYPE (255,r 15,r 15,.ANDI)⟩,
   ⟨188, .base 0x00879793, .SHIFTIOP (8,r 15,r 15,.SLLI), .SHIFTIOP (8,r 15,r 15,.SLLI)⟩,
   ⟨192, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨196, .base 0x00885813, .SHIFTIOP (8,r 16,r 16,.SRLI), .SHIFTIOP (8,r 16,r 16,.SRLI)⟩,
   ⟨200, .base 0x0ff87813, .ITYPE (255,r 16,r 16,.ANDI), .ITYPE (255,r 16,r 16,.ANDI)⟩,
   ⟨204, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨208, .base 0x00879793, .SHIFTIOP (8,r 15,r 15,.SLLI), .SHIFTIOP (8,r 15,r 15,.SLLI)⟩,
   ⟨212, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨216, .base 0x01085813, .SHIFTIOP (16,r 16,r 16,.SRLI), .SHIFTIOP (16,r 16,r 16,.SRLI)⟩,
   ⟨220, .base 0x0ff87813, .ITYPE (255,r 16,r 16,.ANDI), .ITYPE (255,r 16,r 16,.ANDI)⟩,
   ⟨224, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨228, .base 0x00879793, .SHIFTIOP (8,r 15,r 15,.SLLI), .SHIFTIOP (8,r 15,r 15,.SLLI)⟩,
   ⟨232, .base 0x00088813, .ITYPE (0,r 17,r 16,.ADDI), .ITYPE (0,r 17,r 16,.ADDI)⟩,
   ⟨236, .base 0x01885813, .SHIFTIOP (24,r 16,r 16,.SRLI), .SHIFTIOP (24,r 16,r 16,.SRLI)⟩,
   ⟨240, .base 0x0ff87813, .ITYPE (255,r 16,r 16,.ANDI), .ITYPE (255,r 16,r 16,.ANDI)⟩,
   ⟨244, .base 0x0107e7b3, .RTYPE (r 16,r 15,r 15,.OR), .RTYPE (r 16,r 15,r 15,.OR)⟩,
   ⟨248, .base 0x02f13423, .STORE (40,r 15,r 2,8), .STORE (40,r 15,r 2,8)⟩,
   ⟨252, .base 0x06813803, .LOAD (104,r 2,r 16,false,8), .LOAD (104,r 2,r 16,false,8)⟩,
   ⟨256, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨260, .base 0x22580a63, .BTYPE (564,r 5,r 16,.BEQ), .BTYPE (564,r 5,r 16,.BEQ)⟩,
   ⟨264, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨268, .base 0x2c587463, .BTYPE (712,r 5,r 16,.BGEU), .BTYPE (712,r 5,r 16,.BGEU)⟩,
   ⟨272, .base 0x04813783, .LOAD (72,r 2,r 15,false,8), .LOAD (72,r 2,r 15,false,8)⟩,
   ⟨276, .base 0x2c078063, .BTYPE (704,r 0,r 15,.BEQ), .BTYPE (704,r 0,r 15,.BEQ)⟩,
   ⟨280, .base 0x03013803, .LOAD (48,r 2,r 16,false,8), .LOAD (48,r 2,r 16,false,8)⟩,
   ⟨284, .base 0x05013023, .STORE (64,r 16,r 2,8), .STORE (64,r 16,r 2,8)⟩,
   ⟨288, .base 0x07013783, .LOAD (112,r 2,r 15,false,8), .LOAD (112,r 2,r 15,false,8)⟩,
   ⟨292, .base 0x0017f793, .ITYPE (1,r 15,r 15,.ANDI), .ITYPE (1,r 15,r 15,.ANDI)⟩,
   ⟨296, .base 0x00100813, .ITYPE (1,r 0,r 16,.ADDI), .ITYPE (1,r 0,r 16,.ADDI)⟩,
   ⟨300, .base 0x40f80833, .RTYPE (r 15,r 16,r 16,.SUB), .RTYPE (r 15,r 16,r 16,.SUB)⟩,
   ⟨304, .base 0x05013823, .STORE (80,r 16,r 2,8), .STORE (80,r 16,r 2,8)⟩,
   ⟨308, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨312, .base 0x05810613, .ITYPE (88,r 2,r 12,.ADDI), .ITYPE (88,r 2,r 12,.ADDI)⟩,
   ⟨316, .base 0xe45f00ef, .JAL (2035268,r 1), .JAL (2035268,r 1)⟩,
   ⟨320, .base 0x05813783, .LOAD (88,r 2,r 15,false,8), .LOAD (88,r 2,r 15,false,8)⟩,
   ⟨324, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨328, .base 0x28578663, .BTYPE (652,r 5,r 15,.BEQ), .BTYPE (652,r 5,r 15,.BEQ)⟩,
   ⟨332, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨336, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨340, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨344, .base 0x07013803, .LOAD (112,r 2,r 16,false,8), .LOAD (112,r 2,r 16,false,8)⟩,
   ⟨348, .base 0x5d073423, .STORE (1480,r 16,r 14,8), .STORE (1480,r 16,r 14,8)⟩,
   ⟨352, .base 0x1a078e63, .BTYPE (444,r 0,r 15,.BEQ), .BTYPE (444,r 0,r 15,.BEQ)⟩,
   ⟨356, .base 0x05810593, .ITYPE (88,r 2,r 11,.ADDI), .ITYPE (88,r 2,r 11,.ADDI)⟩,
   ⟨360, .base 0x06010613, .ITYPE (96,r 2,r 12,.ADDI), .ITYPE (96,r 2,r 12,.ADDI)⟩,
   ⟨364, .base 0xc34ef0ef, .JAL (2028596,r 1), .JAL (2028596,r 1)⟩,
   ⟨368, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨372, .base 0x03013703, .LOAD (48,r 2,r 14,false,8), .LOAD (48,r 2,r 14,false,8)⟩,
   ⟨376, .base 0x00a70733, .RTYPE (r 10,r 14,r 14,.ADD), .RTYPE (r 10,r 14,r 14,.ADD)⟩,
   ⟨380, .base 0x06013683, .LOAD (96,r 2,r 13,false,8), .LOAD (96,r 2,r 13,false,8)⟩,
   ⟨384, .base 0x5ad73c23, .STORE (1464,r 13,r 14,8), .STORE (1464,r 13,r 14,8)⟩,
   ⟨388, .base 0x05813783, .LOAD (88,r 2,r 15,false,8), .LOAD (88,r 2,r 15,false,8)⟩,
   ⟨392, .base 0x00a787b3, .RTYPE (r 10,r 15,r 15,.ADD), .RTYPE (r 10,r 15,r 15,.ADD)⟩,
   ⟨396, .base 0x02813803, .LOAD (40,r 2,r 16,false,8), .LOAD (40,r 2,r 16,false,8)⟩,
   ⟨400, .base 0x06813883, .LOAD (104,r 2,r 17,false,8), .LOAD (104,r 2,r 17,false,8)⟩,
   ⟨404, .base 0x00089e63, .BTYPE (28,r 0,r 17,.BNE), .BTYPE (28,r 0,r 17,.BNE)⟩,
   ⟨408, .base 0x0487b883, .LOAD (72,r 15,r 17,false,8), .LOAD (72,r 15,r 17,false,8)⟩,
   ⟨412, .base 0x0108f463, .BTYPE (8,r 16,r 17,.BGEU), .BTYPE (8,r 16,r 17,.BGEU)⟩,
   ⟨416, .base 0x2340006f, .JAL (564,r 0), .JAL (564,r 0)⟩,
   ⟨420, .base 0x5d073023, .STORE (1472,r 16,r 14,8), .STORE (1472,r 16,r 14,8)⟩,
   ⟨424, .base 0x24081063, .BTYPE (576,r 0,r 16,.BNE), .BTYPE (576,r 0,r 16,.BNE)⟩,
   ⟨428, .base 0x0100006f, .JAL (16,r 0), .JAL (16,r 0)⟩,
   ⟨432, .base 0x0407b883, .LOAD (64,r 15,r 17,false,8), .LOAD (64,r 15,r 17,false,8)⟩,
   ⟨436, .base 0x010888b3, .RTYPE (r 16,r 17,r 17,.ADD), .RTYPE (r 16,r 17,r 17,.ADD)⟩,
   ⟨440, .base 0x0517b023, .STORE (64,r 17,r 15,8), .STORE (64,r 17,r 15,8)⟩,
   ⟨444, .base 0x05813783, .LOAD (88,r 2,r 15,false,8), .LOAD (88,r 2,r 15,false,8)⟩,
   ⟨448, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨452, .base 0x00a787b3, .RTYPE (r 10,r 15,r 15,.ADD), .RTYPE (r 10,r 15,r 15,.ADD)⟩,
   ⟨456, .base 0x03013803, .LOAD (48,r 2,r 16,false,8), .LOAD (48,r 2,r 16,false,8)⟩,
   ⟨460, .base 0x0f013823, .STORE (240,r 16,r 2,8), .STORE (240,r 16,r 2,8)⟩,
   ⟨464, .base 0x00100813, .ITYPE (1,r 0,r 16,.ADDI), .ITYPE (1,r 0,r 16,.ADDI)⟩,
   ⟨468, .base 0x0f013c23, .STORE (248,r 16,r 2,8), .STORE (248,r 16,r 2,8)⟩,
   ⟨472, .base 0x0007b803, .LOAD (0,r 15,r 16,false,8), .LOAD (0,r 15,r 16,false,8)⟩,
   ⟨476, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨480, .base 0x00d86833, .RTYPE (r 13,r 16,r 16,.OR), .RTYPE (r 13,r 16,r 16,.OR)⟩,
   ⟨484, .base 0x0f013023, .STORE (224,r 16,r 2,8), .STORE (224,r 16,r 2,8)⟩,
   ⟨488, .base 0x00700813, .ITYPE (7,r 0,r 16,.ADDI), .ITYPE (7,r 0,r 16,.ADDI)⟩,
   ⟨492, .base 0x0f013423, .STORE (232,r 16,r 2,8), .STORE (232,r 16,r 2,8)⟩,
   ⟨496, .base 0x5c873803, .LOAD (1480,r 14,r 16,false,8), .LOAD (1480,r 14,r 16,false,8)⟩,
   ⟨500, .base 0x00887813, .ITYPE (8,r 16,r 16,.ANDI), .ITYPE (8,r 16,r 16,.ANDI)⟩,
   ⟨504, .base 0x10080a63, .BTYPE (276,r 0,r 16,.BEQ), .BTYPE (276,r 0,r 16,.BEQ)⟩,
   ⟨508, .base 0x04d13c23, .STORE (88,r 13,r 2,8), .STORE (88,r 13,r 2,8)⟩,
   ⟨512, .base 0x00078693, .ITYPE (0,r 15,r 13,.ADDI), .ITYPE (0,r 15,r 13,.ADDI)⟩,
   ⟨516, .base 0x1386b803, .LOAD (312,r 13,r 16,false,8), .LOAD (312,r 13,r 16,false,8)⟩,
   ⟨520, .base 0x05013423, .STORE (72,r 16,r 2,8), .STORE (72,r 16,r 2,8)⟩,
   ⟨524, .base 0x1206b803, .LOAD (288,r 13,r 16,false,8), .LOAD (288,r 13,r 16,false,8)⟩,
   ⟨528, .base 0x05013823, .STORE (80,r 16,r 2,8), .STORE (80,r 16,r 2,8)⟩,
   ⟨532, .base 0x03013803, .LOAD (48,r 2,r 16,false,8), .LOAD (48,r 2,r 16,false,8)⟩,
   ⟨536, .base 0x07013023, .STORE (96,r 16,r 2,8), .STORE (96,r 16,r 2,8)⟩,
   ⟨540, .base 0x5f080813, .ITYPE (1520,r 16,r 16,.ADDI), .ITYPE (1520,r 16,r 16,.ADDI)⟩,
   ⟨544, .base 0x07013423, .STORE (104,r 16,r 2,8), .STORE (104,r 16,r 2,8)⟩,
   ⟨548, .base 0x5f873803, .LOAD (1528,r 14,r 16,false,8), .LOAD (1528,r 14,r 16,false,8)⟩,
   ⟨552, .base 0x0b013823, .STORE (176,r 16,r 2,8), .STORE (176,r 16,r 2,8)⟩,
   ⟨556, .base 0x60873803, .LOAD (1544,r 14,r 16,false,8), .LOAD (1544,r 14,r 16,false,8)⟩,
   ⟨560, .base 0x0b013c23, .STORE (184,r 16,r 2,8), .STORE (184,r 16,r 2,8)⟩,
   ⟨564, .base 0x0186b803, .LOAD (24,r 13,r 16,false,8), .LOAD (24,r 13,r 16,false,8)⟩,
   ⟨568, .base 0x09013023, .STORE (128,r 16,r 2,8), .STORE (128,r 16,r 2,8)⟩,
   ⟨572, .base 0x0606b803, .LOAD (96,r 13,r 16,false,8), .LOAD (96,r 13,r 16,false,8)⟩,
   ⟨576, .base 0x09013423, .STORE (136,r 16,r 2,8), .STORE (136,r 16,r 2,8)⟩,
   ⟨580, .base 0x0686b803, .LOAD (104,r 13,r 16,false,8), .LOAD (104,r 13,r 16,false,8)⟩,
   ⟨584, .base 0x09013823, .STORE (144,r 16,r 2,8), .STORE (144,r 16,r 2,8)⟩,
   ⟨588, .base 0x0006b803, .LOAD (0,r 13,r 16,false,8), .LOAD (0,r 13,r 16,false,8)⟩,
   ⟨592, .base 0x02081813, .SHIFTIOP (32,r 16,r 16,.SLLI), .SHIFTIOP (32,r 16,r 16,.SLLI)⟩,
   ⟨596, .base 0x02085813, .SHIFTIOP (32,r 16,r 16,.SRLI), .SHIFTIOP (32,r 16,r 16,.SRLI)⟩,
   ⟨600, .base 0x09013c23, .STORE (152,r 16,r 2,8), .STORE (152,r 16,r 2,8)⟩,
   ⟨604, .base 0xfff00813, .ITYPE (4095,r 0,r 16,.ADDI), .ITYPE (4095,r 0,r 16,.ADDI)⟩,
   ⟨608, .base 0x0d013023, .STORE (192,r 16,r 2,8), .STORE (192,r 16,r 2,8)⟩,
   ⟨612, .base 0x0786b883, .LOAD (120,r 13,r 17,false,8), .LOAD (120,r 13,r 17,false,8)⟩,
   ⟨616, .base 0x0b113423, .STORE (168,r 17,r 2,8), .STORE (168,r 17,r 2,8)⟩,
   ⟨620, .base 0x52053783, .LOAD (1312,r 10,r 15,false,8), .LOAD (1312,r 10,r 15,false,8)⟩,
   ⟨624, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨628, .base 0x00588c63, .BTYPE (24,r 5,r 17,.BEQ), .BTYPE (24,r 5,r 17,.BEQ)⟩,
   ⟨632, .base 0x17000813, .ITYPE (368,r 0,r 16,.ADDI), .ITYPE (368,r 0,r 16,.ADDI)⟩,
   ⟨636, .base 0x030888b3, .MUL (r 16,r 17,r 17,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 17,r 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨640, .base 0x00f888b3, .RTYPE (r 15,r 17,r 17,.ADD), .RTYPE (r 15,r 17,r 17,.ADD)⟩,
   ⟨644, .base 0x07088893, .ITYPE (112,r 17,r 17,.ADDI), .ITYPE (112,r 17,r 17,.ADDI)⟩,
   ⟨648, .base 0x07113423, .STORE (104,r 17,r 2,8), .STORE (104,r 17,r 2,8)⟩,
   ⟨652, .base 0x0706b883, .LOAD (112,r 13,r 17,false,8), .LOAD (112,r 13,r 17,false,8)⟩,
   ⟨656, .base 0x0b113023, .STORE (160,r 17,r 2,8), .STORE (160,r 17,r 2,8)⟩,
   ⟨660, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨664, .base 0x07013823, .STORE (112,r 16,r 2,8), .STORE (112,r 16,r 2,8)⟩,
   ⟨668, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨672, .base 0x00588c63, .BTYPE (24,r 5,r 17,.BEQ), .BTYPE (24,r 5,r 17,.BEQ)⟩,
   ⟨676, .base 0x17000813, .ITYPE (368,r 0,r 16,.ADDI), .ITYPE (368,r 0,r 16,.ADDI)⟩,
   ⟨680, .base 0x030888b3, .MUL (r 16,r 17,r 17,⟨.Low,.Signed,.Signed⟩), .MUL (r 16,r 17,r 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨684, .base 0x00f888b3, .RTYPE (r 15,r 17,r 17,.ADD), .RTYPE (r 15,r 17,r 17,.ADD)⟩,
   ⟨688, .base 0x07888893, .ITYPE (120,r 17,r 17,.ADDI), .ITYPE (120,r 17,r 17,.ADDI)⟩,
   ⟨692, .base 0x07113823, .STORE (112,r 17,r 2,8), .STORE (112,r 17,r 2,8)⟩,
   ⟨696, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨700, .base 0x07013c23, .STORE (120,r 16,r 2,8), .STORE (120,r 16,r 2,8)⟩,
   ⟨704, .base 0x0206b803, .LOAD (32,r 13,r 16,false,8), .LOAD (32,r 13,r 16,false,8)⟩,
   ⟨708, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨712, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨716, .base 0x04587063, .BTYPE (64,r 5,r 16,.BGEU), .BTYPE (64,r 5,r 16,.BGEU)⟩,
   ⟨720, .base 0x0386b803, .LOAD (56,r 13,r 16,false,8), .LOAD (56,r 13,r 16,false,8)⟩,
   ⟨724, .base 0xfff00293, .ITYPE (4095,r 0,r 5,.ADDI), .ITYPE (4095,r 0,r 5,.ADDI)⟩,
   ⟨728, .base 0x02580a63, .BTYPE (52,r 5,r 16,.BEQ), .BTYPE (52,r 5,r 16,.BEQ)⟩,
   ⟨732, .base 0x0b800893, .ITYPE (184,r 0,r 17,.ADDI), .ITYPE (184,r 0,r 17,.ADDI)⟩,
   ⟨736, .base 0x03180833, .MUL (r 17,r 16,r 16,⟨.Low,.Signed,.Signed⟩), .MUL (r 17,r 16,r 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨740, .base 0x53053883, .LOAD (1328,r 10,r 17,false,8), .LOAD (1328,r 10,r 17,false,8)⟩,
   ⟨744, .base 0x01180833, .RTYPE (r 17,r 16,r 16,.ADD), .RTYPE (r 17,r 16,r 16,.ADD)⟩,
   ⟨748, .base 0x07013c23, .STORE (120,r 16,r 2,8), .STORE (120,r 16,r 2,8)⟩,
   ⟨752, .base 0x00a80833, .RTYPE (r 10,r 16,r 16,.ADD), .RTYPE (r 10,r 16,r 16,.ADD)⟩,
   ⟨756, .base 0x05083883, .LOAD (80,r 16,r 17,false,8), .LOAD (80,r 16,r 17,false,8)⟩,
   ⟨760, .base 0x0d113423, .STORE (200,r 17,r 2,8), .STORE (200,r 17,r 2,8)⟩,
   ⟨764, .base 0x05883883, .LOAD (88,r 16,r 17,false,8), .LOAD (88,r 16,r 17,false,8)⟩,
   ⟨768, .base 0x0d113823, .STORE (208,r 17,r 2,8), .STORE (208,r 17,r 2,8)⟩,
   ⟨772, .base 0x04883883, .LOAD (72,r 16,r 17,false,8), .LOAD (72,r 16,r 17,false,8)⟩,
   ⟨776, .base 0x0d113c23, .STORE (216,r 17,r 2,8), .STORE (216,r 17,r 2,8)⟩,
   ⟨780, .base 0x04010593, .ITYPE (64,r 2,r 11,.ADDI), .ITYPE (64,r 2,r 11,.ADDI)⟩,
   ⟨784, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨788, .base 0xd7dfd0ef, .JAL (2088316,r 1), .JAL (2088316,r 1)⟩,
   ⟨792, .base 0x0d00006f, .JAL (208,r 0), .JAL (208,r 0)⟩,
   ⟨796, .base 0xfff00793, .ITYPE (4095,r 0,r 15,.ADDI), .ITYPE (4095,r 0,r 15,.ADDI)⟩,
   ⟨800, .base 0x5af73c23, .STORE (1464,r 15,r 14,8), .STORE (1464,r 15,r 14,8)⟩,
   ⟨804, .base 0x06813803, .LOAD (104,r 2,r 16,false,8), .LOAD (104,r 2,r 16,false,8)⟩,
   ⟨808, .base 0x0c081063, .BTYPE (192,r 0,r 16,.BNE), .BTYPE (192,r 0,r 16,.BNE)⟩,
   ⟨812, .base 0x02813803, .LOAD (40,r 2,r 16,false,8), .LOAD (40,r 2,r 16,false,8)⟩,
   ⟨816, .base 0x5d073023, .STORE (1472,r 16,r 14,8), .STORE (1472,r 16,r 14,8)⟩,
   ⟨820, .base 0x0b40006f, .JAL (180,r 0), .JAL (180,r 0)⟩,
   ⟨824, .base 0x07013803, .LOAD (112,r 2,r 16,false,8), .LOAD (112,r 2,r 16,false,8)⟩,
   ⟨828, .base 0x00187813, .ITYPE (1,r 16,r 16,.ANDI), .ITYPE (1,r 16,r 16,.ANDI)⟩,
   ⟨832, .base 0x0a080463, .BTYPE (168,r 0,r 16,.BEQ), .BTYPE (168,r 0,r 16,.BEQ)⟩,
   ⟨836, .base 0x5d873803, .LOAD (1496,r 14,r 16,false,8), .LOAD (1496,r 14,r 16,false,8)⟩,
   ⟨840, .base 0x00400293, .ITYPE (4,r 0,r 5,.ADDI), .ITYPE (4,r 0,r 5,.ADDI)⟩,
   ⟨844, .base 0x08587e63, .BTYPE (156,r 5,r 16,.BGEU), .BTYPE (156,r 5,r 16,.BGEU)⟩,
   ⟨848, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨852, .base 0x02587e63, .BTYPE (60,r 5,r 16,.BGEU), .BTYPE (60,r 5,r 16,.BGEU)⟩,
   ⟨856, .base 0x00081e63, .BTYPE (28,r 0,r 16,.BNE), .BTYPE (28,r 0,r 16,.BNE)⟩,
   ⟨860, .base 0x5e073883, .LOAD (1504,r 14,r 17,false,8), .LOAD (1504,r 14,r 17,false,8)⟩,
   ⟨864, .base 0x0208d893, .SHIFTIOP (32,r 17,r 17,.SRLI), .SHIFTIOP (32,r 17,r 17,.SRLI)⟩,
   ⟨868, .base 0x02089893, .SHIFTIOP (32,r 17,r 17,.SLLI), .SHIFTIOP (32,r 17,r 17,.SLLI)⟩,
   ⟨872, .base 0x00f8e8b3, .RTYPE (r 15,r 17,r 17,.OR), .RTYPE (r 15,r 17,r 17,.OR)⟩,
   ⟨876, .base 0x5f173023, .STORE (1504,r 17,r 14,8), .STORE (1504,r 17,r 14,8)⟩,
   ⟨880, .base 0x0580006f, .JAL (88,r 0), .JAL (88,r 0)⟩,
   ⟨884, .base 0x5e073883, .LOAD (1504,r 14,r 17,false,8), .LOAD (1504,r 14,r 17,false,8)⟩,
   ⟨888, .base 0x02089893, .SHIFTIOP (32,r 17,r 17,.SLLI), .SHIFTIOP (32,r 17,r 17,.SLLI)⟩,
   ⟨892, .base 0x0208d893, .SHIFTIOP (32,r 17,r 17,.SRLI), .SHIFTIOP (32,r 17,r 17,.SRLI)⟩,
   ⟨896, .base 0x02079793, .SHIFTIOP (32,r 15,r 15,.SLLI), .SHIFTIOP (32,r 15,r 15,.SLLI)⟩,
   ⟨900, .base 0x00f8e8b3, .RTYPE (r 15,r 17,r 17,.OR), .RTYPE (r 15,r 17,r 17,.OR)⟩,
   ⟨904, .base 0x5f173023, .STORE (1504,r 17,r 14,8), .STORE (1504,r 17,r 14,8)⟩,
   ⟨908, .base 0x03c0006f, .JAL (60,r 0), .JAL (60,r 0)⟩,
   ⟨912, .base 0x00200293, .ITYPE (2,r 0,r 5,.ADDI), .ITYPE (2,r 0,r 5,.ADDI)⟩,
   ⟨916, .base 0x00581e63, .BTYPE (28,r 5,r 16,.BNE), .BTYPE (28,r 5,r 16,.BNE)⟩,
   ⟨920, .base 0x5e873883, .LOAD (1512,r 14,r 17,false,8), .LOAD (1512,r 14,r 17,false,8)⟩,
   ⟨924, .base 0x0208d893, .SHIFTIOP (32,r 17,r 17,.SRLI), .SHIFTIOP (32,r 17,r 17,.SRLI)⟩,
   ⟨928, .base 0x02089893, .SHIFTIOP (32,r 17,r 17,.SLLI), .SHIFTIOP (32,r 17,r 17,.SLLI)⟩,
   ⟨932, .base 0x00f8e8b3, .RTYPE (r 15,r 17,r 17,.OR), .RTYPE (r 15,r 17,r 17,.OR)⟩,
   ⟨936, .base 0x5f173423, .STORE (1512,r 17,r 14,8), .STORE (1512,r 17,r 14,8)⟩,
   ⟨940, .base 0x01c0006f, .JAL (28,r 0), .JAL (28,r 0)⟩,
   ⟨944, .base 0x5e873883, .LOAD (1512,r 14,r 17,false,8), .LOAD (1512,r 14,r 17,false,8)⟩,
   ⟨948, .base 0x02089893, .SHIFTIOP (32,r 17,r 17,.SLLI), .SHIFTIOP (32,r 17,r 17,.SLLI)⟩,
   ⟨952, .base 0x0208d893, .SHIFTIOP (32,r 17,r 17,.SRLI), .SHIFTIOP (32,r 17,r 17,.SRLI)⟩,
   ⟨956, .base 0x02079793, .SHIFTIOP (32,r 15,r 15,.SLLI), .SHIFTIOP (32,r 15,r 15,.SLLI)⟩,
   ⟨960, .base 0x00f8e8b3, .RTYPE (r 15,r 17,r 17,.OR), .RTYPE (r 15,r 17,r 17,.OR)⟩,
   ⟨964, .base 0x5f173423, .STORE (1512,r 17,r 14,8), .STORE (1512,r 17,r 14,8)⟩,
   ⟨968, .base 0x00180813, .ITYPE (1,r 16,r 16,.ADDI), .ITYPE (1,r 16,r 16,.ADDI)⟩,
   ⟨972, .base 0x5d073c23, .STORE (1496,r 16,r 14,8), .STORE (1496,r 16,r 14,8)⟩,
   ⟨976, .base 0x0180006f, .JAL (24,r 0), .JAL (24,r 0)⟩,
   ⟨980, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨984, .base 0x03813583, .LOAD (56,r 2,r 11,false,8), .LOAD (56,r 2,r 11,false,8)⟩,
   ⟨988, .base 0x01813603, .LOAD (24,r 2,r 12,false,8), .LOAD (24,r 2,r 12,false,8)⟩,
   ⟨992, .base 0x02013683, .LOAD (32,r 2,r 13,false,8), .LOAD (32,r 2,r 13,false,8)⟩,
   ⟨996, .base 0x8bdf00ef, .JAL (2033852,r 1), .JAL (2033852,r 1)⟩,
   ⟨1000, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨1004, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨1008, .base 0x10010113, .ITYPE (256,r 2,r 2,.ADDI), .ITYPE (256,r 2,r 2,.ADDI)⟩,
   ⟨1012, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xf0010113,0x00113423,0x00a13823,0x00c13c23,0x02d13023,0x02b13c23,0x0005b703,0x02e13823,0x00a70733,0x59873883,0x00088793,0x0ff7f793,0x3a079263,0x00088793,0x0087d793,0x0ff7f793,0x06f13423,0x00088793,0x0107d793,0x0ff7f793,0x00879793,0x00088813,0x01885813,0x0ff87813,0x0107e7b3,0x06f13823,0x00088793,0x0207d793,0x0ff7f793,0x00879793,0x00088813,0x02885813,0x0ff87813,0x0107e7b3,0x00879793,0x00088813,0x03085813,0x0ff87813,0x0107e7b3,0x00879793,0x00088813,0x03885813,0x0107e7b3,0x04f13423,0x5a073883,0x00088793,0x0ff7f793,0x00879793,0x00088813,0x00885813,0x0ff87813,0x0107e7b3,0x00879793,0x00088813,0x01085813,0x0ff87813,0x0107e7b3,0x00879793,0x00088813,0x01885813,0x0ff87813,0x0107e7b3,0x02f13423,0x06813803,0x00200293,0x22580a63,0x00200293,0x2c587463,0x04813783,0x2c078063,0x03013803,0x05013023,0x07013783,0x0017f793,0x00100813,0x40f80833,0x05013823,0x04010593,0x05810613,0xe45f00ef,0x05813783,0xfff00293,0x28578663,0x01013503,0x03013703,0x00a70733,0x07013803,0x5d073423,0x1a078e63,0x05810593,0x06010613,0xc34ef0ef,0x01013503,0x03013703,0x00a70733,0x06013683,0x5ad73c23,0x05813783,0x00a787b3,0x02813803,0x06813883,0x00089e63,0x0487b883,0x0108f463,0x2340006f,0x5d073023,0x24081063,0x0100006f,0x0407b883,0x010888b3,0x0517b023,0x05813783,0x04f13023,0x00a787b3,0x03013803,0x0f013823,0x00100813,0x0f013c23,0x0007b803,0x02081813,0x00d86833,0x0f013023,0x00700813,0x0f013423,0x5c873803,0x00887813,0x10080a63,0x04d13c23,0x00078693,0x1386b803,0x05013423,0x1206b803,0x05013823,0x03013803,0x07013023,0x5f080813,0x07013423,0x5f873803,0x0b013823,0x60873803,0x0b013c23,0x0186b803,0x09013023,0x0606b803,0x09013423,0x0686b803,0x09013823,0x0006b803,0x02081813,0x02085813,0x09013c23,0xfff00813,0x0d013023,0x0786b883,0x0b113423,0x52053783,0xfff00293,0x00588c63,0x17000813,0x030888b3,0x00f888b3,0x07088893,0x07113423,0x0706b883,0x0b113023,0x00000813,0x07013823,0xfff00293,0x00588c63,0x17000813,0x030888b3,0x00f888b3,0x07888893,0x07113823,0x00000813,0x07013c23,0x0206b803,0xfff80813,0x00200293,0x04587063,0x0386b803,0xfff00293,0x02580a63,0x0b800893,0x03180833,0x53053883,0x01180833,0x07013c23,0x00a80833,0x05083883,0x0d113423,0x05883883,0x0d113823,0x04883883,0x0d113c23,0x04010593,0x01813603,0xd7dfd0ef,0x0d00006f,0xfff00793,0x5af73c23,0x06813803,0x0c081063,0x02813803,0x5d073023,0x0b40006f,0x07013803,0x00187813,0x0a080463,0x5d873803,0x00400293,0x08587e63,0x00200293,0x02587e63,0x00081e63,0x5e073883,0x0208d893,0x02089893,0x00f8e8b3,0x5f173023,0x0580006f,0x5e073883,0x02089893,0x0208d893,0x02079793,0x00f8e8b3,0x5f173023,0x03c0006f,0x00200293,0x00581e63,0x5e873883,0x0208d893,0x02089893,0x00f8e8b3,0x5f173423,0x01c0006f,0x5e873883,0x02089893,0x0208d893,0x02079793,0x00f8e8b3,0x5f173423,0x00180813,0x5d073c23,0x0180006f,0x01013503,0x03813583,0x01813603,0x02013683,0x8bdf00ef,0x00000513,0x00813083,0x10010113,0x00008067]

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

def executableExtent : Nat := 1016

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

def siteAt (index : Fin 254) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 254) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 254) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 254) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 254) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.YamuxFrame.RISCV64
