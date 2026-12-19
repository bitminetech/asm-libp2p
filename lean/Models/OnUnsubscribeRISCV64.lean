import Models.RISCV64FFlags
import Models.PeerReleaseRISCV64Contract
import Models.IdxFindRISCV64Contract
import Reference.OnUnsubscribe

noncomputable section
set_option maxRecDepth 100000

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := YamuxHeader.RISCV64.Machine
abbrev Encoding := YamuxHeader.RISCV64.Encoding
abbrev Site := YamuxHeader.RISCV64.Site
open YamuxHeader.RISCV64 (encodingAt decodeAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0xf8010113, .ITYPE (3968,r 2,r 2,.ADDI), .ITYPE (3968,r 2,r 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,r 1,r 2,8), .STORE (8,r 1,r 2,8)⟩,
   ⟨8, .base 0x00b13823, .STORE (16,r 11,r 2,8), .STORE (16,r 11,r 2,8)⟩,
   ⟨12, .base 0x06c13823, .STORE (112,r 12,r 2,8), .STORE (112,r 12,r 2,8)⟩,
   ⟨16, .base 0x01053703, .LOAD (16,r 10,r 14,false,8), .LOAD (16,r 10,r 14,false,8)⟩,
   ⟨20, .base 0x01850793, .ITYPE (24,r 10,r 15,.ADDI), .ITYPE (24,r 10,r 15,.ADDI)⟩,
   ⟨24, .base 0x5485b803, .LOAD (1352,r 11,r 16,false,8), .LOAD (1352,r 11,r 16,false,8)⟩,
   ⟨28, .base 0x5405b883, .LOAD (1344,r 11,r 17,false,8), .LOAD (1344,r 11,r 17,false,8)⟩,
   ⟨32, .base 0x011585b3, .RTYPE (r 17,r 11,r 11,.ADD), .RTYPE (r 17,r 11,r 11,.ADD)⟩,
   ⟨36, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨40, .base 0x18080263, .BTYPE (388,r 0,r 16,.BEQ), .BTYPE (388,r 0,r 16,.BEQ)⟩,
   ⟨44, .base 0x0005b883, .LOAD (0,r 11,r 17,false,8), .LOAD (0,r 11,r 17,false,8)⟩,
   ⟨48, .base 0x02088a63, .BTYPE (52,r 0,r 17,.BEQ), .BTYPE (52,r 0,r 17,.BEQ)⟩,
   ⟨52, .base 0x0105b883, .LOAD (16,r 11,r 17,false,8), .LOAD (16,r 11,r 17,false,8)⟩,
   ⟨56, .base 0x02e89663, .BTYPE (44,r 14,r 17,.BNE), .BTYPE (44,r 14,r 17,.BNE)⟩,
   ⟨60, .base 0x02058613, .ITYPE (32,r 11,r 12,.ADDI), .ITYPE (32,r 11,r 12,.ADDI)⟩,
   ⟨64, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨68, .base 0x02e68863, .BTYPE (48,r 14,r 13,.BEQ), .BTYPE (48,r 14,r 13,.BEQ)⟩,
   ⟨72, .base 0x00d788b3, .RTYPE (r 13,r 15,r 17,.ADD), .RTYPE (r 13,r 15,r 17,.ADD)⟩,
   ⟨76, .base 0x0008c883, .LOAD (0,r 17,r 17,true,1), .LOAD (0,r 17,r 17,true,1)⟩,
   ⟨80, .base 0x00d602b3, .RTYPE (r 13,r 12,r 5,.ADD), .RTYPE (r 13,r 12,r 5,.ADD)⟩,
   ⟨84, .base 0x0002c283, .LOAD (0,r 5,r 5,true,1), .LOAD (0,r 5,r 5,true,1)⟩,
   ⟨88, .base 0x00589663, .BTYPE (12,r 5,r 17,.BNE), .BTYPE (12,r 5,r 17,.BNE)⟩,
   ⟨92, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨96, .base 0xfe5ff06f, .JAL (2097124,r 0), .JAL (2097124,r 0)⟩,
   ⟨100, .base 0x00150513, .ITYPE (1,r 10,r 10,.ADDI), .ITYPE (1,r 10,r 10,.ADDI)⟩,
   ⟨104, .base 0x1c858593, .ITYPE (456,r 11,r 11,.ADDI), .ITYPE (456,r 11,r 11,.ADDI)⟩,
   ⟨108, .base 0xfff80813, .ITYPE (4095,r 16,r 16,.ADDI), .ITYPE (4095,r 16,r 16,.ADDI)⟩,
   ⟨112, .base 0xfb9ff06f, .JAL (2097080,r 0), .JAL (2097080,r 0)⟩,
   ⟨116, .base 0x0085b883, .LOAD (8,r 11,r 17,false,8), .LOAD (8,r 11,r 17,false,8)⟩,
   ⟨120, .base 0x0018f293, .ITYPE (1,r 17,r 5,.ANDI), .ITYPE (1,r 17,r 5,.ANDI)⟩,
   ⟨124, .base 0x12028863, .BTYPE (304,r 0,r 5,.BEQ), .BTYPE (304,r 0,r 5,.BEQ)⟩,
   ⟨128, .base 0xff28f893, .ITYPE (4082,r 17,r 17,.ANDI), .ITYPE (4082,r 17,r 17,.ANDI)⟩,
   ⟨132, .base 0x0115b423, .STORE (8,r 17,r 11,8), .STORE (8,r 17,r 11,8)⟩,
   ⟨136, .base 0x00b13c23, .STORE (24,r 11,r 2,8), .STORE (24,r 11,r 2,8)⟩,
   ⟨140, .base 0x04a13c23, .STORE (88,r 10,r 2,8), .STORE (88,r 10,r 2,8)⟩,
   ⟨144, .base 0x01013703, .LOAD (16,r 2,r 14,false,8), .LOAD (16,r 2,r 14,false,8)⟩,
   ⟨148, .base 0x40e587b3, .RTYPE (r 14,r 11,r 15,.SUB), .RTYPE (r 14,r 11,r 15,.SUB)⟩,
   ⟨152, .base 0x04f13423, .STORE (72,r 15,r 2,8), .STORE (72,r 15,r 2,8)⟩,
   ⟨156, .base 0x53073783, .LOAD (1328,r 14,r 15,false,8), .LOAD (1328,r 14,r 15,false,8)⟩,
   ⟨160, .base 0x02f13c23, .STORE (56,r 15,r 2,8), .STORE (56,r 15,r 2,8)⟩,
   ⟨164, .base 0x53873783, .LOAD (1336,r 14,r 15,false,8), .LOAD (1336,r 14,r 15,false,8)⟩,
   ⟨168, .base 0x04f13023, .STORE (64,r 15,r 2,8), .STORE (64,r 15,r 2,8)⟩,
   ⟨172, .base 0x54873803, .LOAD (1352,r 14,r 16,false,8), .LOAD (1352,r 14,r 16,false,8)⟩,
   ⟨176, .base 0x00681813, .SHIFTIOP (6,r 16,r 16,.SLLI), .SHIFTIOP (6,r 16,r 16,.SLLI)⟩,
   ⟨180, .base 0x03013423, .STORE (40,r 16,r 2,8), .STORE (40,r 16,r 2,8)⟩,
   ⟨184, .base 0x55073803, .LOAD (1360,r 14,r 16,false,8), .LOAD (1360,r 14,r 16,false,8)⟩,
   ⟨188, .base 0x01070833, .RTYPE (r 16,r 14,r 16,.ADD), .RTYPE (r 16,r 14,r 16,.ADD)⟩,
   ⟨192, .base 0x00651513, .SHIFTIOP (6,r 10,r 10,.SLLI), .SHIFTIOP (6,r 10,r 10,.SLLI)⟩,
   ⟨196, .base 0x00a80533, .RTYPE (r 10,r 16,r 10,.ADD), .RTYPE (r 10,r 16,r 10,.ADD)⟩,
   ⟨200, .base 0x07013603, .LOAD (112,r 2,r 12,false,8), .LOAD (112,r 2,r 12,false,8)⟩,
   ⟨204, .base 0x00063803, .LOAD (0,r 12,r 16,false,8), .LOAD (0,r 12,r 16,false,8)⟩,
   ⟨208, .base 0x07013023, .STORE (96,r 16,r 2,8), .STORE (96,r 16,r 2,8)⟩,
   ⟨212, .base 0x34873803, .LOAD (840,r 14,r 16,false,8), .LOAD (840,r 14,r 16,false,8)⟩,
   ⟨216, .base 0x07013423, .STORE (104,r 16,r 2,8), .STORE (104,r 16,r 2,8)⟩,
   ⟨220, .base 0x00000693, .ITYPE (0,r 0,r 13,.ADDI), .ITYPE (0,r 0,r 13,.ADDI)⟩,
   ⟨224, .base 0x08078663, .BTYPE (140,r 0,r 15,.BEQ), .BTYPE (140,r 0,r 15,.BEQ)⟩,
   ⟨228, .base 0x00053803, .LOAD (0,r 10,r 16,false,8), .LOAD (0,r 10,r 16,false,8)⟩,
   ⟨232, .base 0x00287813, .ITYPE (2,r 16,r 16,.ANDI), .ITYPE (2,r 16,r 16,.ANDI)⟩,
   ⟨236, .base 0x06080663, .BTYPE (108,r 0,r 16,.BEQ), .BTYPE (108,r 0,r 16,.BEQ)⟩,
   ⟨240, .base 0x02a13023, .STORE (32,r 10,r 2,8), .STORE (32,r 10,r 2,8)⟩,
   ⟨244, .base 0x02f13823, .STORE (48,r 15,r 2,8), .STORE (48,r 15,r 2,8)⟩,
   ⟨248, .base 0x04d13823, .STORE (80,r 13,r 2,8), .STORE (80,r 13,r 2,8)⟩,
   ⟨252, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨256, .base 0x05010593, .ITYPE (80,r 2,r 11,.ADDI), .ITYPE (80,r 2,r 11,.ADDI)⟩,
   ⟨260, .base 0x8ccfa0ef, .JAL (2072780,r 1), .JAL (2072780,r 1)⟩,
   ⟨264, .base 0x00000293, .ITYPE (0,r 0,r 5,.ADDI), .ITYPE (0,r 0,r 5,.ADDI)⟩,
   ⟨268, .base 0x00000313, .ITYPE (0,r 0,r 6,.ADDI), .ITYPE (0,r 0,r 6,.ADDI)⟩,
   ⟨272, .base 0x00000393, .ITYPE (0,r 0,r 7,.ADDI), .ITYPE (0,r 0,r 7,.ADDI)⟩,
   ⟨276, .base 0x00000713, .ITYPE (0,r 0,r 14,.ADDI), .ITYPE (0,r 0,r 14,.ADDI)⟩,
   ⟨280, .base 0x00000793, .ITYPE (0,r 0,r 15,.ADDI), .ITYPE (0,r 0,r 15,.ADDI)⟩,
   ⟨284, .base 0x00000813, .ITYPE (0,r 0,r 16,.ADDI), .ITYPE (0,r 0,r 16,.ADDI)⟩,
   ⟨288, .base 0x00000893, .ITYPE (0,r 0,r 17,.ADDI), .ITYPE (0,r 0,r 17,.ADDI)⟩,
   ⟨292, .base 0x00000e13, .ITYPE (0,r 0,r 28,.ADDI), .ITYPE (0,r 0,r 28,.ADDI)⟩,
   ⟨296, .base 0x00000e93, .ITYPE (0,r 0,r 29,.ADDI), .ITYPE (0,r 0,r 29,.ADDI)⟩,
   ⟨300, .base 0x00000f13, .ITYPE (0,r 0,r 30,.ADDI), .ITYPE (0,r 0,r 30,.ADDI)⟩,
   ⟨304, .base 0x00000f93, .ITYPE (0,r 0,r 31,.ADDI), .ITYPE (0,r 0,r 31,.ADDI)⟩,
   ⟨308, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨312, .base 0x01813583, .LOAD (24,r 2,r 11,false,8), .LOAD (24,r 2,r 11,false,8)⟩,
   ⟨316, .base 0x06010613, .ITYPE (96,r 2,r 12,.ADDI), .ITYPE (96,r 2,r 12,.ADDI)⟩,
   ⟨320, .base 0x01013683, .LOAD (16,r 2,r 13,false,8), .LOAD (16,r 2,r 13,false,8)⟩,
   ⟨324, .base 0x39868693, .ITYPE (920,r 13,r 13,.ADDI), .ITYPE (920,r 13,r 13,.ADDI)⟩,
   ⟨328, .base 0x929fa0ef, .JAL (2074920,r 1), .JAL (2074920,r 1)⟩,
   ⟨332, .base 0x02013503, .LOAD (32,r 2,r 10,false,8), .LOAD (32,r 2,r 10,false,8)⟩,
   ⟨336, .base 0x03013783, .LOAD (48,r 2,r 15,false,8), .LOAD (48,r 2,r 15,false,8)⟩,
   ⟨340, .base 0x05013683, .LOAD (80,r 2,r 13,false,8), .LOAD (80,r 2,r 13,false,8)⟩,
   ⟨344, .base 0x02813803, .LOAD (40,r 2,r 16,false,8), .LOAD (40,r 2,r 16,false,8)⟩,
   ⟨348, .base 0x01050533, .RTYPE (r 16,r 10,r 10,.ADD), .RTYPE (r 16,r 10,r 10,.ADD)⟩,
   ⟨352, .base 0xfff78793, .ITYPE (4095,r 15,r 15,.ADDI), .ITYPE (4095,r 15,r 15,.ADDI)⟩,
   ⟨356, .base 0x00168693, .ITYPE (1,r 13,r 13,.ADDI), .ITYPE (1,r 13,r 13,.ADDI)⟩,
   ⟨360, .base 0xf79ff06f, .JAL (2097016,r 0), .JAL (2097016,r 0)⟩,
   ⟨364, .base 0x04013823, .STORE (80,r 0,r 2,8), .STORE (80,r 0,r 2,8)⟩,
   ⟨368, .base 0x04013c23, .STORE (88,r 0,r 2,8), .STORE (88,r 0,r 2,8)⟩,
   ⟨372, .base 0x06013023, .STORE (96,r 0,r 2,8), .STORE (96,r 0,r 2,8)⟩,
   ⟨376, .base 0x01013503, .LOAD (16,r 2,r 10,false,8), .LOAD (16,r 2,r 10,false,8)⟩,
   ⟨380, .base 0x03810593, .ITYPE (56,r 2,r 11,.ADDI), .ITYPE (56,r 2,r 11,.ADDI)⟩,
   ⟨384, .base 0xca0f90ef, .JAL (2069664,r 1), .JAL (2069664,r 1)⟩,
   ⟨388, .base 0x01813503, .LOAD (24,r 2,r 10,false,8), .LOAD (24,r 2,r 10,false,8)⟩,
   ⟨392, .base 0x00853583, .LOAD (8,r 10,r 11,false,8), .LOAD (8,r 10,r 11,false,8)⟩,
   ⟨396, .base 0x13853603, .LOAD (312,r 10,r 12,false,8), .LOAD (312,r 10,r 12,false,8)⟩,
   ⟨400, .base 0x00c5e5b3, .RTYPE (r 12,r 11,r 11,.OR), .RTYPE (r 12,r 11,r 11,.OR)⟩,
   ⟨404, .base 0x12053603, .LOAD (288,r 10,r 12,false,8), .LOAD (288,r 10,r 12,false,8)⟩,
   ⟨408, .base 0x00c5e5b3, .RTYPE (r 12,r 11,r 11,.OR), .RTYPE (r 12,r 11,r 11,.OR)⟩,
   ⟨412, .base 0x12853603, .LOAD (296,r 10,r 12,false,8), .LOAD (296,r 10,r 12,false,8)⟩,
   ⟨416, .base 0x00c5e5b3, .RTYPE (r 12,r 11,r 11,.OR), .RTYPE (r 12,r 11,r 11,.OR)⟩,
   ⟨420, .base 0x00059463, .BTYPE (8,r 0,r 11,.BNE), .BTYPE (8,r 0,r 11,.BNE)⟩,
   ⟨424, .base 0x00053023, .STORE (0,r 0,r 10,8), .STORE (0,r 0,r 10,8)⟩,
   ⟨428, .base 0x00000513, .ITYPE (0,r 0,r 10,.ADDI), .ITYPE (0,r 0,r 10,.ADDI)⟩,
   ⟨432, .base 0x00813083, .LOAD (8,r 2,r 1,false,8), .LOAD (8,r 2,r 1,false,8)⟩,
   ⟨436, .base 0x08010113, .ITYPE (128,r 2,r 2,.ADDI), .ITYPE (128,r 2,r 2,.ADDI)⟩,
   ⟨440, .base 0x00008067, .JALR (0,r 1,r 0), .JALR (0,r 1,r 0)⟩]

def words : List (BitVec 32) :=
  [0xf8010113,0x00113423,0x00b13823,0x06c13823,0x01053703,0x01850793,0x5485b803,0x5405b883,0x011585b3,0x00000513,0x18080263,0x0005b883,0x02088a63,0x0105b883,0x02e89663,0x02058613,0x00000693,0x02e68863,0x00d788b3,0x0008c883,0x00d602b3,0x0002c283,0x00589663,0x00168693,0xfe5ff06f,0x00150513,0x1c858593,0xfff80813,0xfb9ff06f,0x0085b883,0x0018f293,0x12028863,0xff28f893,0x0115b423,0x00b13c23,0x04a13c23,0x01013703,0x40e587b3,0x04f13423,0x53073783,0x02f13c23,0x53873783,0x04f13023,0x54873803,0x00681813,0x03013423,0x55073803,0x01070833,0x00651513,0x00a80533,0x07013603,0x00063803,0x07013023,0x34873803,0x07013423,0x00000693,0x08078663,0x00053803,0x00287813,0x06080663,0x02a13023,0x02f13823,0x04d13823,0x01013503,0x05010593,0x8ccfa0ef,0x00000293,0x00000313,0x00000393,0x00000713,0x00000793,0x00000813,0x00000893,0x00000e13,0x00000e93,0x00000f13,0x00000f93,0x02013503,0x01813583,0x06010613,0x01013683,0x39868693,0x929fa0ef,0x02013503,0x03013783,0x05013683,0x02813803,0x01050533,0xfff78793,0x00168693,0xf79ff06f,0x04013823,0x04013c23,0x06013023,0x01013503,0x03810593,0xca0f90ef,0x01813503,0x00853583,0x13853603,0x00c5e5b3,0x12053603,0x00c5e5b3,0x12853603,0x00c5e5b3,0x00059463,0x00053023,0x00000513,0x00813083,0x08010113,0x00008067]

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

def executableExtent : Nat := 444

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

def siteAt (index : Fin 111) : Site := sites[index.val]

def sitePC (base : BitVec 64) (index : Fin 111) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt index).offset

def sequentialTarget (base : BitVec 64) (index : Fin 111) : BitVec 64 :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : BitVec 64) (index : Fin 111) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

def finishAt (s : Machine) (target : BitVec 64) : Machine := put s .PC target

def writeAdvanced (base : BitVec 64) (index : Fin 111) (s : Machine)
    (r : Register) (value : RegisterType r) : Machine :=
  finishAt (put (prepared base index s) r value) (sequentialTarget base index)

end Libp2p.OnUnsubscribe.RISCV64
