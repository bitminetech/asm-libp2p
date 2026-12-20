import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.PeerScore

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

private abbrev fr : BitVec 5 → fregidx := .Fregidx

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
   ⟨60, .base 0x00058493, .ITYPE (0,r 11,r 9,.ADDI), .ITYPE (0,r 11,r 9,.ADDI)⟩,
   ⟨64, .base 0x00063a83, .LOAD (0,r 12,r 21,false,8), .LOAD (0,r 12,r 21,false,8)⟩,
   ⟨68, .base 0x00068c13, .ITYPE (0,r 13,r 24,.ADDI), .ITYPE (0,r 13,r 24,.ADDI)⟩,
   ⟨72, .base 0x00058513, .ITYPE (0,r 11,r 10,.ADDI), .ITYPE (0,r 11,r 10,.ADDI)⟩,
   ⟨76, .base 0xf2000053, .F_UN_F_TYPE_D (r 0,fr 0,.FMV_D_X), .F_UN_F_TYPE_D (r 0,fr 0,.FMV_D_X)⟩,
   ⟨80, .base 0x398cb283, .LOAD (920,r 25,r 5,false,8), .LOAD (920,r 25,r 5,false,8)⟩,
   ⟨84, .base 0x20028063, .BTYPE (512,r 0,r 5,.BEQ), .BTYPE (512,r 0,r 5,.BEQ)⟩,
   ⟨88, .base 0x41950533, .RTYPE (r 25,r 10,r 10,.SUB), .RTYPE (r 25,r 10,r 10,.SUB)⟩,
   ⟨92, .base 0x08a13023, .STORE (128,r 10,r 2,8), .STORE (128,r 10,r 2,8)⟩,
   ⟨96, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨100, .base 0x08010593, .ITYPE (128,r 2,r 11,.ADDI), .ITYPE (128,r 2,r 11,.ADDI)⟩,
   ⟨104, .base 0x08810613, .ITYPE (136,r 2,r 12,.ADDI), .ITYPE (136,r 2,r 12,.ADDI)⟩,
   ⟨108, .base 0xe75fa0ef, .JAL (2076276,r 1), .JAL (2076276,r 1)⟩,
   ⟨112, .base 0x08813503, .LOAD (136,r 2,r 10,false,8), .LOAD (136,r 2,r 10,false,8)⟩,
   ⟨116, .base 0x00050913, .ITYPE (0,r 10,r 18,.ADDI), .ITYPE (0,r 10,r 18,.ADDI)⟩,
   ⟨120, .base 0x00000993, .ITYPE (0,r 0,r 19,.ADDI), .ITYPE (0,r 0,r 19,.ADDI)⟩,
   ⟨124, .base 0x548cba03, .LOAD (1352,r 25,r 20,false,8), .LOAD (1352,r 25,r 20,false,8)⟩,
   ⟨128, .base 0x1349fa63, .BTYPE (308,r 20,r 19,.BGEU), .BTYPE (308,r 20,r 19,.BGEU)⟩,
   ⟨132, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
   ⟨136, .base 0x08a13823, .STORE (144,r 10,r 2,8), .STORE (144,r 10,r 2,8)⟩,
   ⟨140, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨144, .base 0x09010593, .ITYPE (144,r 2,r 11,.ADDI), .ITYPE (144,r 2,r 11,.ADDI)⟩,
   ⟨148, .base 0x09810613, .ITYPE (152,r 2,r 12,.ADDI), .ITYPE (152,r 2,r 12,.ADDI)⟩,
   ⟨152, .base 0xd99ff0ef, .JAL (2096536,r 1), .JAL (2096536,r 1)⟩,
   ⟨156, .base 0x09813503, .LOAD (152,r 2,r 10,false,8), .LOAD (152,r 2,r 10,false,8)⟩,
   ⟨160, .base 0x10050663, .BTYPE (268,r 0,r 10,.BEQ), .BTYPE (268,r 0,r 10,.BEQ)⟩,
   ⟨164, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨168, .base 0x00050b13, .ITYPE (0,r 10,r 22,.ADDI), .ITYPE (0,r 10,r 22,.ADDI)⟩,
   ⟨172, .base 0x00090513, .ITYPE (0,r 18,r 10,.ADDI), .ITYPE (0,r 18,r 10,.ADDI)⟩,
   ⟨176, .base 0x00098593, .ITYPE (0,r 19,r 11,.ADDI), .ITYPE (0,r 19,r 11,.ADDI)⟩,
   ⟨180, .base 0x08a13823, .STORE (144,r 10,r 2,8), .STORE (144,r 10,r 2,8)⟩,
   ⟨184, .base 0x08b13c23, .STORE (152,r 11,r 2,8), .STORE (152,r 11,r 2,8)⟩,
   ⟨188, .base 0x0ae13423, .STORE (168,r 14,r 2,8), .STORE (168,r 14,r 2,8)⟩,
   ⟨192, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨196, .base 0x09010593, .ITYPE (144,r 2,r 11,.ADDI), .ITYPE (144,r 2,r 11,.ADDI)⟩,
   ⟨200, .base 0x0a010613, .ITYPE (160,r 2,r 12,.ADDI), .ITYPE (160,r 2,r 12,.ADDI)⟩,
   ⟨204, .base 0xe95fa0ef, .JAL (2076308,r 1), .JAL (2076308,r 1)⟩,
   ⟨208, .base 0x0a013503, .LOAD (160,r 2,r 10,false,8), .LOAD (160,r 2,r 10,false,8)⟩,
   ⟨212, .base 0x09813583, .LOAD (152,r 2,r 11,false,8), .LOAD (152,r 2,r 11,false,8)⟩,
   ⟨216, .base 0x0a813703, .LOAD (168,r 2,r 14,false,8), .LOAD (168,r 2,r 14,false,8)⟩,
   ⟨220, .base 0x00ac8533, .RTYPE (r 10,r 25,r 10,.ADD), .RTYPE (r 10,r 25,r 10,.ADD)⟩,
   ⟨224, .base 0x00050b93, .ITYPE (0,r 10,r 23,.ADDI), .ITYPE (0,r 10,r 23,.ADDI)⟩,
   ⟨228, .base 0xf20000d3, .F_UN_F_TYPE_D (r 0,fr 1,.FMV_D_X), .F_UN_F_TYPE_D (r 0,fr 1,.FMV_D_X)⟩,
   ⟨232, .base 0x000bb283, .LOAD (0,r 23,r 5,false,8), .LOAD (0,r 23,r 5,false,8)⟩,
   ⟨236, .base 0x0022f293, .ITYPE (2,r 5,r 5,.ANDI), .ITYPE (2,r 5,r 5,.ANDI)⟩,
   ⟨240, .base 0x06028e63, .BTYPE (124,r 0,r 5,.BEQ), .BTYPE (124,r 0,r 5,.BEQ)⟩,
   ⟨244, .base 0x008bb303, .LOAD (8,r 23,r 6,false,8), .LOAD (8,r 23,r 6,false,8)⟩,
   ⟨248, .base 0x406a8333, .RTYPE (r 6,r 21,r 6,.SUB), .RTYPE (r 6,r 21,r 6,.SUB)⟩,
   ⟨252, .base 0x010b3383, .LOAD (16,r 22,r 7,false,8), .LOAD (16,r 22,r 7,false,8)⟩,
   ⟨256, .base 0x00039463, .BTYPE (8,r 0,r 7,.BNE), .BTYPE (8,r 0,r 7,.BNE)⟩,
   ⟨260, .base 0x00100393, .ITYPE (1,r 0,r 7,.ADDI), .ITYPE (1,r 0,r 7,.ADDI)⟩,
   ⟨264, .base 0x02735e33, .DIV (r 7,r 6,r 28,true), .DIV (r 7,r 6,r 28,true)⟩,
   ⟨268, .base 0xd23e7553, .F_UN_RM_XF_TYPE_D (r 28,.RM_DYN,fr 10,.FCVT_D_LU), .F_UN_RM_XF_TYPE_D (r 28,.RM_DYN,fr 10,.FCVT_D_LU)⟩,
   ⟨272, .base 0x018b3587, .LOAD_FP (24,r 22,fr 11,8), .LOAD_FP (24,r 22,fr 11,8)⟩,
   ⟨276, .base 0xa2a52f53, .F_BIN_X_TYPE_D (fr 10,fr 10,r 30,.FEQ_D), .F_BIN_X_TYPE_D (fr 10,fr 10,r 30,.FEQ_D)⟩,
   ⟨280, .base 0xa2b5afd3, .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D), .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D)⟩,
   ⟨284, .base 0x01ff7f33, .RTYPE (r 31,r 30,r 30,.AND), .RTYPE (r 31,r 30,r 30,.AND)⟩,
   ⟨288, .base 0x2ab50553, .F_BIN_F_TYPE_D (fr 11,fr 10,fr 10,.FMIN_D), .F_BIN_F_TYPE_D (fr 11,fr 10,fr 10,.FMIN_D)⟩,
   ⟨292, .base 0x000f1863, .BTYPE (16,r 0,r 30,.BNE), .BTYPE (16,r 0,r 30,.BNE)⟩,
   ⟨296, .base 0x00ffff37, .UTYPE (4095,r 30,.LUI), .UTYPE (4095,r 30,.LUI)⟩,
   ⟨300, .base 0x027f1f13, .SHIFTIOP (39,r 30,r 30,.SLLI), .SHIFTIOP (39,r 30,r 30,.SLLI)⟩,
   ⟨304, .base 0xf20f0553, .F_UN_F_TYPE_D (r 30,fr 10,.FMV_D_X), .F_UN_F_TYPE_D (r 30,fr 10,.FMV_D_X)⟩,
   ⟨308, .base 0x008b3587, .LOAD_FP (8,r 22,fr 11,8), .LOAD_FP (8,r 22,fr 11,8)⟩,
   ⟨312, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨316, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
   ⟨320, .base 0x058b3383, .LOAD (88,r 22,r 7,false,8), .LOAD (88,r 22,r 7,false,8)⟩,
   ⟨324, .base 0x0263f463, .BTYPE (40,r 6,r 7,.BGEU), .BTYPE (40,r 6,r 7,.BGEU)⟩,
   ⟨328, .base 0x020bb507, .LOAD_FP (32,r 23,fr 10,8), .LOAD_FP (32,r 23,fr 10,8)⟩,
   ⟨332, .base 0x048b3587, .LOAD_FP (72,r 22,fr 11,8), .LOAD_FP (72,r 22,fr 11,8)⟩,
   ⟨336, .base 0xa2b512d3, .F_BIN_X_TYPE_D (fr 11,fr 10,r 5,.FLT_D), .F_BIN_X_TYPE_D (fr 11,fr 10,r 5,.FLT_D)⟩,
   ⟨340, .base 0x00028c63, .BTYPE (24,r 0,r 5,.BEQ), .BTYPE (24,r 0,r 5,.BEQ)⟩,
   ⟨344, .base 0x0aa5f553, .F_BIN_RM_TYPE_D (fr 10,fr 11,.RM_DYN,fr 10,.FSUB_D), .F_BIN_RM_TYPE_D (fr 10,fr 11,.RM_DYN,fr 10,.FSUB_D)⟩,
   ⟨348, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
   ⟨352, .base 0x038b3587, .LOAD_FP (56,r 22,fr 11,8), .LOAD_FP (56,r 22,fr 11,8)⟩,
   ⟨356, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨360, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
   ⟨364, .base 0x018bb507, .LOAD_FP (24,r 23,fr 10,8), .LOAD_FP (24,r 23,fr 10,8)⟩,
   ⟨368, .base 0x020b3587, .LOAD_FP (32,r 22,fr 11,8), .LOAD_FP (32,r 22,fr 11,8)⟩,
   ⟨372, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨376, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
   ⟨380, .base 0x028bb507, .LOAD_FP (40,r 23,fr 10,8), .LOAD_FP (40,r 23,fr 10,8)⟩,
   ⟨384, .base 0x068b3587, .LOAD_FP (104,r 22,fr 11,8), .LOAD_FP (104,r 22,fr 11,8)⟩,
   ⟨388, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨392, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
   ⟨396, .base 0x030bb507, .LOAD_FP (48,r 23,fr 10,8), .LOAD_FP (48,r 23,fr 10,8)⟩,
   ⟨400, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
   ⟨404, .base 0x078b3587, .LOAD_FP (120,r 22,fr 11,8), .LOAD_FP (120,r 22,fr 11,8)⟩,
   ⟨408, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨412, .base 0x0310f0d3, .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 1,.RM_DYN,fr 1,.FADD_D)⟩,
   ⟨416, .base 0x000b3587, .LOAD_FP (0,r 22,fr 11,8), .LOAD_FP (0,r 22,fr 11,8)⟩,
   ⟨420, .base 0x12b0f8d3, .F_BIN_RM_TYPE_D (fr 11,fr 1,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 1,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨424, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩,
   ⟨428, .base 0x00198993, .ITYPE (1,r 19,r 19,.ADDI), .ITYPE (1,r 19,r 19,.ADDI)⟩,
   ⟨432, .base 0xed1ff06f, .JAL (2096848,r 0), .JAL (2096848,r 0)⟩,
   ⟨436, .base 0x410cb587, .LOAD_FP (1040,r 25,fr 11,8), .LOAD_FP (1040,r 25,fr 11,8)⟩,
   ⟨440, .base 0xf2000653, .F_UN_F_TYPE_D (r 0,fr 12,.FMV_D_X), .F_UN_F_TYPE_D (r 0,fr 12,.FMV_D_X)⟩,
   ⟨444, .base 0xa2b612d3, .F_BIN_X_TYPE_D (fr 11,fr 12,r 5,.FLT_D), .F_BIN_X_TYPE_D (fr 11,fr 12,r 5,.FLT_D)⟩,
   ⟨448, .base 0x02028263, .BTYPE (36,r 0,r 5,.BEQ), .BTYPE (36,r 0,r 5,.BEQ)⟩,
   ⟨452, .base 0xa2002f53, .F_BIN_X_TYPE_D (fr 0,fr 0,r 30,.FEQ_D), .F_BIN_X_TYPE_D (fr 0,fr 0,r 30,.FEQ_D)⟩,
   ⟨456, .base 0xa2b5afd3, .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D), .F_BIN_X_TYPE_D (fr 11,fr 11,r 31,.FEQ_D)⟩,
   ⟨460, .base 0x01ff7f33, .RTYPE (r 31,r 30,r 30,.AND), .RTYPE (r 31,r 30,r 30,.AND)⟩,
   ⟨464, .base 0x2ab00053, .F_BIN_F_TYPE_D (fr 11,fr 0,fr 0,.FMIN_D), .F_BIN_F_TYPE_D (fr 11,fr 0,fr 0,.FMIN_D)⟩,
   ⟨468, .base 0x000f1863, .BTYPE (16,r 0,r 30,.BNE), .BTYPE (16,r 0,r 30,.BNE)⟩,
   ⟨472, .base 0x00ffff37, .UTYPE (4095,r 30,.LUI), .UTYPE (4095,r 30,.LUI)⟩,
   ⟨476, .base 0x027f1f13, .SHIFTIOP (39,r 30,r 30,.SLLI), .SHIFTIOP (39,r 30,r 30,.SLLI)⟩,
   ⟨480, .base 0xf20f0053, .F_UN_F_TYPE_D (r 30,fr 0,.FMV_D_X), .F_UN_F_TYPE_D (r 30,fr 0,.FMV_D_X)⟩,
   ⟨484, .base 0x0784b507, .LOAD_FP (120,r 9,fr 10,8), .LOAD_FP (120,r 9,fr 10,8)⟩,
   ⟨488, .base 0x3e0cb587, .LOAD_FP (992,r 25,fr 11,8), .LOAD_FP (992,r 25,fr 11,8)⟩,
   ⟨492, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨496, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩,
   ⟨500, .base 0x06013827, .STORE_FP (112,fr 0,r 2,8), .STORE_FP (112,fr 0,r 2,8)⟩,
   ⟨504, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
   ⟨508, .base 0x06048593, .ITYPE (96,r 9,r 11,.ADDI), .ITYPE (96,r 9,r 11,.ADDI)⟩,
   ⟨512, .base 0x07810613, .ITYPE (120,r 2,r 12,.ADDI), .ITYPE (120,r 2,r 12,.ADDI)⟩,
   ⟨516, .base 0x09c000ef, .JAL (156,r 1), .JAL (156,r 1)⟩,
   ⟨520, .base 0x07813503, .LOAD (120,r 2,r 10,false,8), .LOAD (120,r 2,r 10,false,8)⟩,
   ⟨524, .base 0x07013007, .LOAD_FP (112,r 2,fr 0,8), .LOAD_FP (112,r 2,fr 0,8)⟩,
   ⟨528, .base 0x3f0cb283, .LOAD (1008,r 25,r 5,false,8), .LOAD (1008,r 25,r 5,false,8)⟩,
   ⟨532, .base 0x00a2fe63, .BTYPE (28,r 10,r 5,.BGEU), .BTYPE (28,r 10,r 5,.BGEU)⟩,
   ⟨536, .base 0x40550533, .RTYPE (r 5,r 10,r 10,.SUB), .RTYPE (r 5,r 10,r 10,.SUB)⟩,
   ⟨540, .base 0xd2357553, .F_UN_RM_XF_TYPE_D (r 10,.RM_DYN,fr 10,.FCVT_D_LU), .F_UN_RM_XF_TYPE_D (r 10,.RM_DYN,fr 10,.FCVT_D_LU)⟩,
   ⟨544, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
   ⟨548, .base 0x3e8cb587, .LOAD_FP (1000,r 25,fr 11,8), .LOAD_FP (1000,r 25,fr 11,8)⟩,
   ⟨552, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨556, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩,
   ⟨560, .base 0x0804b507, .LOAD_FP (128,r 9,fr 10,8), .LOAD_FP (128,r 9,fr 10,8)⟩,
   ⟨564, .base 0x400cb587, .LOAD_FP (1024,r 25,fr 11,8), .LOAD_FP (1024,r 25,fr 11,8)⟩,
   ⟨568, .base 0xa2a592d3, .F_BIN_X_TYPE_D (fr 10,fr 11,r 5,.FLT_D), .F_BIN_X_TYPE_D (fr 10,fr 11,r 5,.FLT_D)⟩,
   ⟨572, .base 0x00028c63, .BTYPE (24,r 0,r 5,.BEQ), .BTYPE (24,r 0,r 5,.BEQ)⟩,
   ⟨576, .base 0x0ab57553, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 10,.FSUB_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 10,.FSUB_D)⟩,
   ⟨580, .base 0x12a57553, .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D), .F_BIN_RM_TYPE_D (fr 10,fr 10,.RM_DYN,fr 10,.FMUL_D)⟩,
   ⟨584, .base 0x3f8cb587, .LOAD_FP (1016,r 25,fr 11,8), .LOAD_FP (1016,r 25,fr 11,8)⟩,
   ⟨588, .base 0x12b578d3, .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D), .F_BIN_RM_TYPE_D (fr 11,fr 10,.RM_DYN,fr 17,.FMUL_D)⟩,
   ⟨592, .base 0x03107053, .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D), .F_BIN_RM_TYPE_D (fr 17,fr 0,.RM_DYN,fr 0,.FADD_D)⟩,
   ⟨596, .base 0x000c3027, .STORE_FP (0,fr 0,r 24,8), .STORE_FP (0,fr 0,r 24,8)⟩,
   ⟨600, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨604, .base 0x00013083, .LOAD (0,r 2,r 1,false,8), .LOAD (0,r 2,r 1,false,8)⟩,
   ⟨608, .base 0x00813403, .LOAD (8,r 2,r 8,false,8), .LOAD (8,r 2,r 8,false,8)⟩,
   ⟨612, .base 0x01013483, .LOAD (16,r 2,r 9,false,8), .LOAD (16,r 2,r 9,false,8)⟩,
   ⟨616, .base 0x01813903, .LOAD (24,r 2,r 18,false,8), .LOAD (24,r 2,r 18,false,8)⟩,
   ⟨620, .base 0x02013983, .LOAD (32,r 2,r 19,false,8), .LOAD (32,r 2,r 19,false,8)⟩,
   ⟨624, .base 0x02813a03, .LOAD (40,r 2,r 20,false,8), .LOAD (40,r 2,r 20,false,8)⟩,
   ⟨628, .base 0x03013a83, .LOAD (48,r 2,r 21,false,8), .LOAD (48,r 2,r 21,false,8)⟩,
   ⟨632, .base 0x03813b03, .LOAD (56,r 2,r 22,false,8), .LOAD (56,r 2,r 22,false,8)⟩,
   ⟨636, .base 0x04013b83, .LOAD (64,r 2,r 23,false,8), .LOAD (64,r 2,r 23,false,8)⟩,
   ⟨640, .base 0x04813c03, .LOAD (72,r 2,r 24,false,8), .LOAD (72,r 2,r 24,false,8)⟩,
   ⟨644, .base 0x05013c83, .LOAD (80,r 2,r 25,false,8), .LOAD (80,r 2,r 25,false,8)⟩,
   ⟨648, .base 0x05813d03, .LOAD (88,r 2,r 26,false,8), .LOAD (88,r 2,r 26,false,8)⟩,
   ⟨652, .base 0x06013d83, .LOAD (96,r 2,r 27,false,8), .LOAD (96,r 2,r 27,false,8)⟩,
   ⟨656, .base 0x0b010113, .ITYPE (176,r 2,r 2,.ADDI), .ITYPE (176,r 2,r 2,.ADDI)⟩,
   ⟨660, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xf5010113,0x00113023,0x00813423,0x00913823,0x01213c23,0x03313023,0x03413423,0x03513823,0x03613c23,0x05713023,0x05813423,0x05913823,0x05a13c23,0x07b13023,0x00050c93,0x00058493,0x00063a83,0x00068c13,0x00058513,0xf2000053,0x398cb283,0x20028063,0x41950533,0x08a13023,0x000c8513,0x08010593,0x08810613,0xe75fa0ef,0x08813503,0x00050913,0x00000993,0x548cba03,0x1349fa63,0x00098513,0x08a13823,0x000c8513,0x09010593,0x09810613,0xd99ff0ef,0x09813503,0x10050663,0x00ac8533,0x00050b13,0x00090513,0x00098593,0x08a13823,0x08b13c23,0x0ae13423,0x000c8513,0x09010593,0x0a010613,0xe95fa0ef,0x0a013503,0x09813583,0x0a813703,0x00ac8533,0x00050b93,0xf20000d3,0x000bb283,0x0022f293,0x06028e63,0x008bb303,0x406a8333,0x010b3383,0x00039463,0x00100393,0x02735e33,0xd23e7553,0x018b3587,0xa2a52f53,0xa2b5afd3,0x01ff7f33,0x2ab50553,0x000f1863,0x00ffff37,0x027f1f13,0xf20f0553,0x008b3587,0x12b578d3,0x0310f0d3,0x058b3383,0x0263f463,0x020bb507,0x048b3587,0xa2b512d3,0x00028c63,0x0aa5f553,0x12a57553,0x038b3587,0x12b578d3,0x0310f0d3,0x018bb507,0x020b3587,0x12b578d3,0x0310f0d3,0x028bb507,0x068b3587,0x12b578d3,0x0310f0d3,0x030bb507,0x12a57553,0x078b3587,0x12b578d3,0x0310f0d3,0x000b3587,0x12b0f8d3,0x03107053,0x00198993,0xed1ff06f,0x410cb587,0xf2000653,0xa2b612d3,0x02028263,0xa2002f53,0xa2b5afd3,0x01ff7f33,0x2ab00053,0x000f1863,0x00ffff37,0x027f1f13,0xf20f0053,0x0784b507,0x3e0cb587,0x12b578d3,0x03107053,0x06013827,0x000c8513,0x06048593,0x07810613,0x09c000ef,0x07813503,0x07013007,0x3f0cb283,0x00a2fe63,0x40550533,0xd2357553,0x12a57553,0x3e8cb587,0x12b578d3,0x03107053,0x0804b507,0x400cb587,0xa2a592d3,0x00028c63,0x0ab57553,0x12a57553,0x3f8cb587,0x12b578d3,0x03107053,0x000c3027,0x00000513,0x00013083,0x00813403,0x01013483,0x01813903,0x02013983,0x02813a03,0x03013a83,0x03813b03,0x04013b83,0x04813c03,0x05013c83,0x05813d03,0x06013d83,0x0b010113,0x00008067]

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

abbrev put := Discv5.RISCV64.LinuxRAM.put

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def executableExtent : Nat := 664

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Observation := PeerRelease.RISCV64.Observation
abbrev granulesAt := IdxFind.RISCV64.granulesAt

def dataRegister (s : Machine) : regidx → Option (BitVec 64)
  | .Regidx 1 => s.regs.get? .x1
  | .Regidx 2 => s.regs.get? .x2
  | .Regidx 3 => s.regs.get? .x3
  | .Regidx 4 => s.regs.get? .x4
  | .Regidx 5 => s.regs.get? .x5
  | .Regidx 6 => s.regs.get? .x6
  | .Regidx 7 => s.regs.get? .x7
  | .Regidx 8 => s.regs.get? .x8
  | .Regidx 9 => s.regs.get? .x9
  | .Regidx 10 => s.regs.get? .x10
  | .Regidx 11 => s.regs.get? .x11
  | .Regidx 12 => s.regs.get? .x12
  | .Regidx 13 => s.regs.get? .x13
  | .Regidx 14 => s.regs.get? .x14
  | .Regidx 15 => s.regs.get? .x15
  | .Regidx 16 => s.regs.get? .x16
  | .Regidx 17 => s.regs.get? .x17
  | .Regidx 18 => s.regs.get? .x18
  | .Regidx 19 => s.regs.get? .x19
  | .Regidx 20 => s.regs.get? .x20
  | .Regidx 21 => s.regs.get? .x21
  | .Regidx 22 => s.regs.get? .x22
  | .Regidx 23 => s.regs.get? .x23
  | .Regidx 24 => s.regs.get? .x24
  | .Regidx 25 => s.regs.get? .x25
  | .Regidx 26 => s.regs.get? .x26
  | .Regidx 27 => s.regs.get? .x27
  | .Regidx 28 => s.regs.get? .x28
  | .Regidx 29 => s.regs.get? .x29
  | .Regidx 30 => s.regs.get? .x30
  | .Regidx 31 => s.regs.get? .x31
  | _ => none

def observe (base : BitVec 64) (site : Site) (s : Machine) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding,
    match site.scalar with
    | .LOAD_FP (offset, src, _, width) | .STORE_FP (offset, _, src, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | .LOAD (offset, src, _, _, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | .STORE (offset, _, src, width) =>
      (dataRegister s src).map fun p => (p + sign_extend (m := 64) offset, width)
    | _ => none⟩

def siteAt (index : Fin 166) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 166) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 166) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 166) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 166) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.PeerScore.RISCV64
