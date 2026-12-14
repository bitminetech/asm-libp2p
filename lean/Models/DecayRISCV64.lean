import Models.DecayImage
import Models.YamuxHeaderRISCV64
import Models.RISCV64FFlags
import Models.RISCV64LinuxRAM

noncomputable section

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM (LinuxMapping)

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Site := YamuxHeader.RISCV64.Site

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites0 : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x0005b303, .LOAD (0, r 11, r 6, false, 8), .LOAD (0, r 11, r 6, false, 8)⟩,
   ⟨8, .compressed 0x6210, .C_LD (0, c 4, c 4), .LOAD (0, r 12, r 12, false, 8)⟩,
   ⟨10, .base 0x0062c6b3, .RTYPE (r 6, r 5, r 13, .XOR), .RTYPE (r 6, r 5, r 13, .XOR)⟩,
   ⟨14, .compressed 0x92fd, .C_SRLI (63, c 5), .SHIFTIOP (63, r 13, r 13, .SRLI)⟩,
   ⟨16, .compressed 0x16fe, .C_SLLI (63, r 13), .SHIFTIOP (63, r 13, r 13, .SLLI)⟩,
   ⟨18, .base 0x00129713, .SHIFTIOP (1, r 5, r 14, .SLLI), .SHIFTIOP (1, r 5, r 14, .SLLI)⟩,
   ⟨22, .compressed 0x9355, .C_SRLI (53, c 6), .SHIFTIOP (53, r 14, r 14, .SRLI)⟩,
   ⟨24, .base 0x00131793, .SHIFTIOP (1, r 6, r 15, .SLLI), .SHIFTIOP (1, r 6, r 15, .SLLI)⟩,
   ⟨28, .compressed 0x93d5, .C_SRLI (53, c 7), .SHIFTIOP (53, r 15, r 15, .SRLI)⟩,
   ⟨30, .compressed 0x02b2, .C_SLLI (12, r 5), .SHIFTIOP (12, r 5, r 5, .SLLI)⟩,
   ⟨32, .base 0x00c2d293, .SHIFTIOP (12, r 5, r 5, .SRLI), .SHIFTIOP (12, r 5, r 5, .SRLI)⟩,
   ⟨36, .compressed 0x0332, .C_SLLI (12, r 6), .SHIFTIOP (12, r 6, r 6, .SLLI)⟩,
   ⟨38, .base 0x00c35313, .SHIFTIOP (12, r 6, r 6, .SRLI), .SHIFTIOP (12, r 6, r 6, .SRLI)⟩]

def sites1 : List Site :=
  [⟨42, .base 0x7ff00813, .ITYPE (2047, r 0, r 16, .ADDI), .ITYPE (2047, r 0, r 16, .ADDI)⟩,
   ⟨46, .compressed 0x4881, .C_LI (0, r 17), .ITYPE (0, r 0, r 17, .ADDI)⟩,
   ⟨48, .base 0x19070b63, .BTYPE (406, r 16, r 14, .BEQ), .BTYPE (406, r 16, r 14, .BEQ)⟩,
   ⟨52, .base 0x19078963, .BTYPE (402, r 16, r 15, .BEQ), .BTYPE (402, r 16, r 15, .BEQ)⟩,
   ⟨56, .compressed 0x4805, .C_LI (1, r 16), .ITYPE (1, r 0, r 16, .ADDI)⟩,
   ⟨58, .base 0x03481393, .SHIFTIOP (52, r 16, r 7, .SLLI), .SHIFTIOP (52, r 16, r 7, .SLLI)⟩,
   ⟨62, .compressed 0xe319, .C_BNEZ (3, c 6), .BTYPE (6, r 0, r 14, .BNE)⟩,
   ⟨64, .compressed 0x8742, .C_MV (r 14, r 16), .RTYPE (r 16, r 0, r 14, .ADD)⟩,
   ⟨66, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   ⟨68, .base 0x0072e2b3, .RTYPE (r 7, r 5, r 5, .OR), .RTYPE (r 7, r 5, r 5, .OR)⟩,
   ⟨72, .compressed 0xe399, .C_BNEZ (3, c 7), .BTYPE (6, r 0, r 15, .BNE)⟩,
   ⟨74, .compressed 0x87c2, .C_MV (r 15, r 16), .RTYPE (r 16, r 0, r 15, .ADD)⟩,
   ⟨76, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   ⟨78, .base 0x00736333, .RTYPE (r 7, r 6, r 6, .OR), .RTYPE (r 7, r 6, r 6, .OR)⟩]

def sites2 : List Site :=
  [⟨82, .base 0x16028663, .BTYPE (364, r 0, r 5, .BEQ), .BTYPE (364, r 0, r 5, .BEQ)⟩,
   ⟨86, .base 0x16030463, .BTYPE (360, r 0, r 6, .BEQ), .BTYPE (360, r 0, r 6, .BEQ)⟩,
   ⟨90, .base 0x00f703b3, .RTYPE (r 15, r 14, r 7, .ADD), .RTYPE (r 15, r 14, r 7, .ADD)⟩,
   ⟨94, .base 0xbcd38393, .ITYPE (3021, r 7, r 7, .ADDI), .ITYPE (3021, r 7, r 7, .ADDI)⟩,
   ⟨98, .base 0xbcd38393, .ITYPE (3021, r 7, r 7, .ADDI), .ITYPE (3021, r 7, r 7, .ADDI)⟩,
   ⟨102, .base 0x0262be33, .MUL (r 6, r 5, r 28, { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned }), .MUL (r 6, r 5, r 28, { result_part := .High, signed_rs1 := .Unsigned, signed_rs2 := .Unsigned })⟩,
   ⟨106, .base 0x026282b3, .MUL (r 6, r 5, r 5, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }), .MUL (r 6, r 5, r 5, { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed })⟩,
   ⟨110, .compressed 0x8ef2, .C_MV (r 29, r 28), .RTYPE (r 28, r 0, r 29, .ADD)⟩,
   ⟨112, .base 0x04000f13, .ITYPE (64, r 0, r 30, .ADDI), .ITYPE (64, r 0, r 30, .ADDI)⟩,
   ⟨116, .base 0x000e1463, .BTYPE (8, r 0, r 28, .BNE), .BTYPE (8, r 0, r 28, .BNE)⟩,
   ⟨120, .compressed 0x8e96, .C_MV (r 29, r 5), .RTYPE (r 5, r 0, r 29, .ADD)⟩,
   ⟨122, .compressed 0x4f01, .C_LI (0, r 30), .ITYPE (0, r 0, r 30, .ADDI)⟩,
   ⟨124, .base 0x020edf93, .SHIFTIOP (32, r 29, r 31, .SRLI), .SHIFTIOP (32, r 29, r 31, .SRLI)⟩,
   ⟨128, .base 0x000f8563, .BTYPE (10, r 0, r 31, .BEQ), .BTYPE (10, r 0, r 31, .BEQ)⟩]

def sites3 : List Site :=
  [⟨132, .compressed 0x8efe, .C_MV (r 29, r 31), .RTYPE (r 31, r 0, r 29, .ADD)⟩,
   ⟨134, .base 0x020f0f13, .ITYPE (32, r 30, r 30, .ADDI), .ITYPE (32, r 30, r 30, .ADDI)⟩,
   ⟨138, .base 0x010edf93, .SHIFTIOP (16, r 29, r 31, .SRLI), .SHIFTIOP (16, r 29, r 31, .SRLI)⟩,
   ⟨142, .base 0x000f8463, .BTYPE (8, r 0, r 31, .BEQ), .BTYPE (8, r 0, r 31, .BEQ)⟩,
   ⟨146, .compressed 0x8efe, .C_MV (r 29, r 31), .RTYPE (r 31, r 0, r 29, .ADD)⟩,
   ⟨148, .compressed 0x0f41, .C_ADDI (16, r 30), .ITYPE (16, r 30, r 30, .ADDI)⟩,
   ⟨150, .base 0x008edf93, .SHIFTIOP (8, r 29, r 31, .SRLI), .SHIFTIOP (8, r 29, r 31, .SRLI)⟩,
   ⟨154, .base 0x000f8463, .BTYPE (8, r 0, r 31, .BEQ), .BTYPE (8, r 0, r 31, .BEQ)⟩,
   ⟨158, .compressed 0x8efe, .C_MV (r 29, r 31), .RTYPE (r 31, r 0, r 29, .ADD)⟩,
   ⟨160, .compressed 0x0f21, .C_ADDI (8, r 30), .ITYPE (8, r 30, r 30, .ADDI)⟩,
   ⟨162, .base 0x004edf93, .SHIFTIOP (4, r 29, r 31, .SRLI), .SHIFTIOP (4, r 29, r 31, .SRLI)⟩,
   ⟨166, .base 0x000f8463, .BTYPE (8, r 0, r 31, .BEQ), .BTYPE (8, r 0, r 31, .BEQ)⟩,
   ⟨170, .compressed 0x8efe, .C_MV (r 29, r 31), .RTYPE (r 31, r 0, r 29, .ADD)⟩,
   ⟨172, .compressed 0x0f11, .C_ADDI (4, r 30), .ITYPE (4, r 30, r 30, .ADDI)⟩]

def sites4 : List Site :=
  [⟨174, .base 0x002edf93, .SHIFTIOP (2, r 29, r 31, .SRLI), .SHIFTIOP (2, r 29, r 31, .SRLI)⟩,
   ⟨178, .base 0x000f8463, .BTYPE (8, r 0, r 31, .BEQ), .BTYPE (8, r 0, r 31, .BEQ)⟩,
   ⟨182, .compressed 0x8efe, .C_MV (r 29, r 31), .RTYPE (r 31, r 0, r 29, .ADD)⟩,
   ⟨184, .compressed 0x0f09, .C_ADDI (2, r 30), .ITYPE (2, r 30, r 30, .ADDI)⟩,
   ⟨186, .base 0x001edf93, .SHIFTIOP (1, r 29, r 31, .SRLI), .SHIFTIOP (1, r 29, r 31, .SRLI)⟩,
   ⟨190, .base 0x000f8463, .BTYPE (8, r 0, r 31, .BEQ), .BTYPE (8, r 0, r 31, .BEQ)⟩,
   ⟨194, .compressed 0x8efe, .C_MV (r 29, r 31), .RTYPE (r 31, r 0, r 29, .ADD)⟩,
   ⟨196, .compressed 0x0f05, .C_ADDI (1, r 30), .ITYPE (1, r 30, r 30, .ADDI)⟩,
   ⟨198, .compressed 0x9f1e, .C_ADD (r 30, r 7), .RTYPE (r 7, r 30, r 30, .ADD)⟩,
   ⟨200, .base 0xfccf0f13, .ITYPE (4044, r 30, r 30, .ADDI), .ITYPE (4044, r 30, r 30, .ADDI)⟩,
   ⟨204, .base 0xbce00e93, .ITYPE (3022, r 0, r 29, .ADDI), .ITYPE (3022, r 0, r 29, .ADDI)⟩,
   ⟨208, .base 0x01df5363, .BTYPE (6, r 29, r 30, .BGE), .BTYPE (6, r 29, r 30, .BGE)⟩,
   ⟨212, .compressed 0x8f76, .C_MV (r 30, r 29), .RTYPE (r 29, r 0, r 30, .ADD)⟩,
   ⟨214, .base 0x433f0713, .ITYPE (1075, r 30, r 14, .ADDI), .ITYPE (1075, r 30, r 14, .ADDI)⟩]

def sites5 : List Site :=
  [⟨218, .base 0x407f0f33, .RTYPE (r 7, r 30, r 30, .SUB), .RTYPE (r 7, r 30, r 30, .SUB)⟩,
   ⟨222, .base 0x0a0f0263, .BTYPE (164, r 0, r 30, .BEQ), .BTYPE (164, r 0, r 30, .BEQ)⟩,
   ⟨226, .base 0x04000e93, .ITYPE (64, r 0, r 29, .ADDI), .ITYPE (64, r 0, r 29, .ADDI)⟩,
   ⟨230, .base 0x05df4563, .BTYPE (74, r 29, r 30, .BLT), .BTYPE (74, r 29, r 30, .BLT)⟩,
   ⟨234, .base 0x03df0b63, .BTYPE (54, r 29, r 30, .BEQ), .BTYPE (54, r 29, r 30, .BEQ)⟩,
   ⟨238, .base 0x08000f93, .ITYPE (128, r 0, r 31, .ADDI), .ITYPE (128, r 0, r 31, .ADDI)⟩,
   ⟨242, .base 0x09ff5663, .BTYPE (140, r 31, r 30, .BGE), .BTYPE (140, r 31, r 30, .BGE)⟩,
   ⟨246, .base 0x41df0f33, .RTYPE (r 29, r 30, r 30, .SUB), .RTYPE (r 29, r 30, r 30, .SUB)⟩,
   ⟨250, .base 0x41ee8fb3, .RTYPE (r 30, r 29, r 31, .SUB), .RTYPE (r 30, r 29, r 31, .SUB)⟩,
   ⟨254, .base 0x01fe1333, .RTYPE (r 31, r 28, r 6, .SLL), .RTYPE (r 31, r 28, r 6, .SLL)⟩,
   ⟨258, .base 0x03f35e93, .SHIFTIOP (63, r 6, r 29, .SRLI), .SHIFTIOP (63, r 6, r 29, .SRLI)⟩,
   ⟨262, .compressed 0x0306, .C_SLLI (1, r 6), .SHIFTIOP (1, r 6, r 6, .SLLI)⟩,
   ⟨264, .base 0x03f35393, .SHIFTIOP (63, r 6, r 7, .SRLI), .SHIFTIOP (63, r 6, r 7, .SRLI)⟩,
   ⟨268, .compressed 0x4f85, .C_LI (1, r 31), .ITYPE (1, r 0, r 31, .ADDI)⟩]

def sites6 : List Site :=
  [⟨270, .base 0x01ff1463, .BTYPE (8, r 31, r 30, .BNE), .BTYPE (8, r 31, r 30, .BNE)⟩,
   ⟨274, .base 0x03f2d393, .SHIFTIOP (63, r 5, r 7, .SRLI), .SHIFTIOP (63, r 5, r 7, .SRLI)⟩,
   ⟨278, .base 0x00536333, .RTYPE (r 5, r 6, r 6, .OR), .RTYPE (r 5, r 6, r 6, .OR)⟩,
   ⟨282, .base 0x01ee52b3, .RTYPE (r 30, r 28, r 5, .SRL), .RTYPE (r 30, r 28, r 5, .SRL)⟩,
   ⟨286, .compressed 0xa805, .C_J 24, .JAL (48, r 0)⟩,
   ⟨288, .base 0x03f2de93, .SHIFTIOP (63, r 5, r 29, .SRLI), .SHIFTIOP (63, r 5, r 29, .SRLI)⟩,
   ⟨292, .base 0x00129313, .SHIFTIOP (1, r 5, r 6, .SLLI), .SHIFTIOP (1, r 5, r 6, .SLLI)⟩,
   ⟨296, .base 0x03f35393, .SHIFTIOP (63, r 6, r 7, .SRLI), .SHIFTIOP (63, r 6, r 7, .SRLI)⟩,
   ⟨300, .compressed 0x82f2, .C_MV (r 5, r 28), .RTYPE (r 28, r 0, r 5, .ADD)⟩,
   ⟨302, .compressed 0xa005, .C_J 16, .JAL (32, r 0)⟩,
   ⟨304, .base 0x41ee8fb3, .RTYPE (r 30, r 29, r 31, .SUB), .RTYPE (r 30, r 29, r 31, .SUB)⟩,
   ⟨308, .base 0x01f29333, .RTYPE (r 31, r 5, r 6, .SLL), .RTYPE (r 31, r 5, r 6, .SLL)⟩,
   ⟨312, .base 0x03f35e93, .SHIFTIOP (63, r 6, r 29, .SRLI), .SHIFTIOP (63, r 6, r 29, .SRLI)⟩,
   ⟨316, .compressed 0x0306, .C_SLLI (1, r 6), .SHIFTIOP (1, r 6, r 6, .SLLI)⟩]

def sites7 : List Site :=
  [⟨318, .base 0x03f35393, .SHIFTIOP (63, r 6, r 7, .SRLI), .SHIFTIOP (63, r 6, r 7, .SRLI)⟩,
   ⟨322, .base 0x01e2d2b3, .RTYPE (r 30, r 5, r 5, .SRL), .RTYPE (r 30, r 5, r 5, .SRL)⟩,
   ⟨326, .base 0x01fe1e33, .RTYPE (r 31, r 28, r 28, .SLL), .RTYPE (r 31, r 28, r 28, .SLL)⟩,
   ⟨330, .base 0x01c2e2b3, .RTYPE (r 28, r 5, r 5, .OR), .RTYPE (r 28, r 5, r 5, .OR)⟩,
   ⟨334, .base 0x00603333, .RTYPE (r 6, r 0, r 6, .SLTU), .RTYPE (r 6, r 0, r 6, .SLTU)⟩,
   ⟨338, .base 0x01d368b3, .RTYPE (r 29, r 6, r 17, .OR), .RTYPE (r 29, r 6, r 17, .OR)⟩,
   ⟨342, .base 0x0012ff93, .ITYPE (1, r 5, r 31, .ANDI), .ITYPE (1, r 5, r 31, .ANDI)⟩,
   ⟨346, .base 0x01f36333, .RTYPE (r 31, r 6, r 6, .OR), .RTYPE (r 31, r 6, r 6, .OR)⟩,
   ⟨350, .base 0x01d37333, .RTYPE (r 29, r 6, r 6, .AND), .RTYPE (r 29, r 6, r 6, .AND)⟩,
   ⟨354, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨356, .compressed 0x4f85, .C_LI (1, r 31), .ITYPE (1, r 0, r 31, .ADDI)⟩,
   ⟨358, .base 0x01f71e63, .BTYPE (28, r 31, r 14, .BNE), .BTYPE (28, r 31, r 14, .BNE)⟩,
   ⟨362, .base 0x00030c63, .BTYPE (24, r 0, r 6, .BEQ), .BTYPE (24, r 0, r 6, .BEQ)⟩,
   ⟨366, .base 0x00039a63, .BTYPE (20, r 0, r 7, .BNE), .BTYPE (20, r 0, r 7, .BNE)⟩]

def sites8 : List Site :=
  [⟨370, .compressed 0x1fd2, .C_SLLI (52, r 31), .SHIFTIOP (52, r 31, r 31, .SLLI)⟩,
   ⟨372, .base 0x01f29763, .BTYPE (14, r 31, r 5, .BNE), .BTYPE (14, r 31, r 5, .BNE)⟩,
   ⟨376, .base 0x0028e893, .ITYPE (2, r 17, r 17, .ORI), .ITYPE (2, r 17, r 17, .ORI)⟩,
   ⟨380, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   ⟨382, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨384, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨386, .base 0x0342d313, .SHIFTIOP (52, r 5, r 6, .SRLI), .SHIFTIOP (52, r 5, r 6, .SRLI)⟩,
   ⟨390, .base 0x02030263, .BTYPE (36, r 0, r 6, .BEQ), .BTYPE (36, r 0, r 6, .BEQ)⟩,
   ⟨394, .base 0x00135313, .SHIFTIOP (1, r 6, r 6, .SRLI), .SHIFTIOP (1, r 6, r 6, .SRLI)⟩,
   ⟨398, .compressed 0x971a, .C_ADD (r 14, r 6), .RTYPE (r 6, r 14, r 14, .ADD)⟩,
   ⟨400, .base 0x0062d2b3, .RTYPE (r 6, r 5, r 5, .SRL), .RTYPE (r 6, r 5, r 5, .SRL)⟩,
   ⟨404, .base 0x7ff00313, .ITYPE (2047, r 0, r 6, .ADDI), .ITYPE (2047, r 0, r 6, .ADDI)⟩,
   ⟨408, .base 0x00675e63, .BTYPE (28, r 6, r 14, .BGE), .BTYPE (28, r 6, r 14, .BGE)⟩,
   ⟨412, .compressed 0x02b2, .C_SLLI (12, r 5), .SHIFTIOP (12, r 5, r 5, .SLLI)⟩]

def sites9 : List Site :=
  [⟨414, .base 0x00c2d293, .SHIFTIOP (12, r 5, r 5, .SRLI), .SHIFTIOP (12, r 5, r 5, .SRLI)⟩,
   ⟨418, .compressed 0x1752, .C_SLLI (52, r 14), .SHIFTIOP (52, r 14, r 14, .SLLI)⟩,
   ⟨420, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩,
   ⟨424, .compressed 0xa821, .C_J 12, .JAL (24, r 0)⟩,
   ⟨426, .base 0x00189313, .SHIFTIOP (1, r 17, r 6, .SLLI), .SHIFTIOP (1, r 17, r 6, .SLLI)⟩,
   ⟨430, .base 0x0068e8b3, .RTYPE (r 6, r 17, r 17, .OR), .RTYPE (r 6, r 17, r 17, .OR)⟩,
   ⟨434, .compressed 0xa039, .C_J 7, .JAL (14, r 0)⟩,
   ⟨436, .compressed 0x4895, .C_LI (5, r 17), .ITYPE (5, r 0, r 17, .ADDI)⟩,
   ⟨438, .base 0x7ff00293, .ITYPE (2047, r 0, r 5, .ADDI), .ITYPE (2047, r 0, r 5, .ADDI)⟩,
   ⟨442, .compressed 0x12d2, .C_SLLI (52, r 5), .SHIFTIOP (52, r 5, r 5, .SLLI)⟩,
   ⟨444, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨446, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨448, .base 0x00d2e2b3, .RTYPE (r 13, r 5, r 5, .OR), .RTYPE (r 13, r 5, r 5, .OR)⟩,
   ⟨452, .compressed 0xa815, .C_J 26, .JAL (52, r 0)⟩]

def sites10 : List Site :=
  [⟨454, .base 0x01070963, .BTYPE (18, r 16, r 14, .BEQ), .BTYPE (18, r 16, r 14, .BEQ)⟩,
   ⟨458, .base 0x02031263, .BTYPE (36, r 0, r 6, .BNE), .BTYPE (36, r 0, r 6, .BNE)⟩,
   ⟨462, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩,
   ⟨466, .base 0xfe0292e3, .BTYPE ((-28), r 0, r 5, .BNE), .BTYPE ((-28), r 0, r 5, .BNE)⟩,
   ⟨470, .compressed 0xa821, .C_J 12, .JAL (24, r 0)⟩,
   ⟨472, .base 0x00029b63, .BTYPE (22, r 0, r 5, .BNE), .BTYPE (22, r 0, r 5, .BNE)⟩,
   ⟨476, .base 0x01078763, .BTYPE (14, r 16, r 15, .BEQ), .BTYPE (14, r 16, r 15, .BEQ)⟩,
   ⟨480, .base 0x00f36333, .RTYPE (r 15, r 6, r 6, .OR), .RTYPE (r 15, r 6, r 6, .OR)⟩,
   ⟨484, .base 0xfc0319e3, .BTYPE ((-46), r 0, r 6, .BNE), .BTYPE ((-46), r 0, r 6, .BNE)⟩,
   ⟨488, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   ⟨490, .base 0xfc0306e3, .BTYPE ((-52), r 0, r 6, .BEQ), .BTYPE ((-52), r 0, r 6, .BEQ)⟩,
   ⟨494, .base 0x00fff2b7, .UTYPE (4095, r 5, .LUI), .UTYPE (4095, r 5, .LUI)⟩,
   ⟨498, .compressed 0x129e, .C_SLLI (39, r 5), .SHIFTIOP (39, r 5, r 5, .SLLI)⟩,
   ⟨500, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩]

def sites11 : List Site :=
  [⟨502, .compressed 0xa035, .C_J 22, .JAL (44, r 0)⟩,
   ⟨504, .base 0x00161313, .SHIFTIOP (1, r 12, r 6, .SLLI), .SHIFTIOP (1, r 12, r 6, .SLLI)⟩,
   ⟨508, .base 0x00135313, .SHIFTIOP (1, r 6, r 6, .SRLI), .SHIFTIOP (1, r 6, r 6, .SRLI)⟩,
   ⟨512, .base 0x7ff00393, .ITYPE (2047, r 0, r 7, .ADDI), .ITYPE (2047, r 0, r 7, .ADDI)⟩,
   ⟨516, .compressed 0x13d2, .C_SLLI (52, r 7), .SHIFTIOP (52, r 7, r 7, .SLLI)⟩,
   ⟨518, .base 0x0063ec63, .BTYPE (24, r 6, r 7, .BLTU), .BTYPE (24, r 6, r 7, .BLTU)⟩,
   ⟨522, .base 0x00064c63, .BTYPE (24, r 0, r 12, .BLT), .BTYPE (24, r 0, r 12, .BLT)⟩,
   ⟨526, .base 0x00129393, .SHIFTIOP (1, r 5, r 7, .SLLI), .SHIFTIOP (1, r 5, r 7, .SLLI)⟩,
   ⟨530, .base 0x0013d393, .SHIFTIOP (1, r 7, r 7, .SRLI), .SHIFTIOP (1, r 7, r 7, .SRLI)⟩,
   ⟨534, .base 0x0063f663, .BTYPE (12, r 6, r 7, .BGEU), .BTYPE (12, r 6, r 7, .BGEU)⟩,
   ⟨538, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨540, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   ⟨542, .base 0x0108e893, .ITYPE (16, r 17, r 17, .ORI), .ITYPE (16, r 17, r 17, .ORI)⟩,
   ⟨546, .base 0x0018a073, .CSRReg (1, r 17, r 0, .CSRRS), .CSRReg (1, r 17, r 0, .CSRRS)⟩]

def sites12 : List Site :=
  [⟨550, .base 0x00553023, .STORE (0, r 5, r 10, 8), .STORE (0, r 5, r 10, 8)⟩,
   ⟨554, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨556, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def sites : List Site :=
  sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4 ++ sites5 ++ sites6 ++ sites7 ++ sites8 ++ sites9 ++ sites10 ++ sites11 ++ sites12

set_option maxRecDepth 1000000 in
theorem linked_bytes : (sites.flatMap (fun site => site.encoding.bytes)).map (fun byte => UInt8.ofNat byte.toNat) = image := by
  decide +kernel

def imageBits : List (BitVec 8) := image.map UInt8.toBitVec

def executableExtent : Nat := 560

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i, i < imageBits.length → mapping.byteAt (base + BitVec.ofNat 64 i) = imageBits[i]!

def fetchedEncoding : YamuxHeader.RISCV64.Encoding → FetchResult
  | .compressed bits => .F_RVC bits
  | .base bits => .F_Base bits

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_SRLI (imm, dst) => some (execute_C_SRLI imm dst)
  | _ => none

def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .RTYPE (rs2, rs1, dst, op) => execute_RTYPE rs2 rs1 dst op
  | .MUL (rs2, rs1, dst, op) => execute_MUL rs2 rs1 dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | .CSRReg (selector, src, dst, .CSRRS) =>
    if selector = 1#12 ∧ dst == zreg then Libp2p.RISCV64.FFlags.csrSetFFlags src
    else pure (.Illegal_Instruction ())
  | _ => pure (.Illegal_Instruction ())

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

end Libp2p.Decay.RISCV64
