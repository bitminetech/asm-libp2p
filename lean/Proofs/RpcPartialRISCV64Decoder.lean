import Models.RpcPartialRISCV64
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.YamuxHeader.RISCV64 (encodingAt decodeAt)

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem decodeMultiply0 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x03180833 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply1 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x030787b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply2 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x03170733 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

def block0 : List Site :=
  [⟨0, .base 0xe1010113, .ITYPE (3600,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (3600,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8), .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8), .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8), .STORE (24,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8), .STORE (32,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨20, .base 0x02d13423, .STORE (40,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (40,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨24, .base 0x4c053703, .LOAD (1216,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (1216,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨28, .base 0x2c070a63, .BTYPE (724,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ), .BTYPE (724,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ)⟩,
   ⟨32, .base 0x0005b783, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨36, .base 0x53053703, .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨40, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨44, .base 0x00078813, .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨48, .base 0x0b800893, .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨52, .base 0x03180833, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨56, .base 0x01070733, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨60, .base 0x04873883, .LOAD (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨64, .base 0x0408f893, .ITYPE (64,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ANDI), .ITYPE (64,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ANDI)⟩,
   ⟨68, .base 0x2a088663, .BTYPE (684,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (684,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨72, .base 0x00073803, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨76, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨80, .base 0x00f86833, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR)⟩,
   ⟨84, .base 0x03013823, .STORE (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨88, .base 0x0085b703, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨92, .base 0x02e13c23, .STORE (56,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨96, .base 0x0105b783, .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨100, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨104, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨108, .base 0x05013423, .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨112, .base 0x05013823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨116, .base 0x05013c23, .STORE (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨120, .base 0x07013023, .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨124, .base 0x07013423, .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨128, .base 0x07013823, .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨132, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨136, .base 0x09013023, .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨140, .base 0x09013423, .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩]

def block1 : List Site :=
  [⟨144, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨148, .base 0x03813703, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨152, .base 0x00e50533, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ADD)⟩,
   ⟨156, .base 0xff857513, .ITYPE (4088,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ANDI), .ITYPE (4088,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ANDI)⟩,
   ⟨160, .base 0x00777713, .ITYPE (7,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI), .ITYPE (7,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI)⟩,
   ⟨164, .base 0x08e13823, .STORE (144,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (144,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨168, .base 0x04013783, .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨172, .base 0x08f13c23, .STORE (152,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (152,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨176, .base 0x09010593, .ITYPE (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨180, .base 0xb6df90ef, .JAL (2071404,LeanRV64D.regidx.Regidx 1), .JAL (2071404,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨184, .base 0x09013703, .LOAD (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨188, .base 0x08070a63, .BTYPE (148,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ), .BTYPE (148,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ)⟩,
   ⟨192, .base 0x00100293, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨196, .base 0x22571663, .BTYPE (556,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (556,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨200, .base 0x03813703, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨204, .base 0x04013783, .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨208, .base 0x0b813803, .LOAD (184,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (184,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨212, .base 0x410787b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SUB), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SUB)⟩,
   ⟨216, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨220, .base 0x00e80833, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨224, .base 0x03013c23, .STORE (56,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨228, .base 0x0a013783, .LOAD (160,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (160,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨232, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨236, .base 0xfa5792e3, .BTYPE (8100,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (8100,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨240, .base 0x09813783, .LOAD (152,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (152,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨244, .base 0x0a813803, .LOAD (168,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (168,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨248, .base 0x01070733, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨252, .base 0x0b013883, .LOAD (176,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (176,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨256, .base 0x00100293, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨260, .base 0x02578463, .BTYPE (40,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (40,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨264, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨268, .base 0x02578663, .BTYPE (44,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (44,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨272, .base 0x00300293, .ITYPE (3,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (3,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨276, .base 0x02578863, .BTYPE (48,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (48,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨280, .base 0x00400293, .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨284, .base 0xf6579ae3, .BTYPE (8052,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (8052,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE)⟩]

def block2 : List Site :=
  [⟨288, .base 0x06e13423, .STORE (104,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨292, .base 0x07113823, .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨296, .base 0xf69ff06f, .JAL (2097000,LeanRV64D.regidx.Regidx 0), .JAL (2097000,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨300, .base 0x06e13c23, .STORE (120,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨304, .base 0x09113023, .STORE (128,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (128,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨308, .base 0xf5dff06f, .JAL (2096988,LeanRV64D.regidx.Regidx 0), .JAL (2096988,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨312, .base 0x04e13423, .STORE (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨316, .base 0x05113823, .STORE (80,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨320, .base 0xf51ff06f, .JAL (2096976,LeanRV64D.regidx.Regidx 0), .JAL (2096976,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨324, .base 0x04e13c23, .STORE (88,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (88,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨328, .base 0x07113023, .STORE (96,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨332, .base 0xf45ff06f, .JAL (2096964,LeanRV64D.regidx.Regidx 0), .JAL (2096964,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨336, .base 0x04813783, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨340, .base 0x18078e63, .BTYPE (412,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (412,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨344, .base 0x08013803, .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨348, .base 0x18080a63, .BTYPE (404,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (404,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨352, .base 0x10100293, .ITYPE (257,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (257,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨356, .base 0x18587663, .BTYPE (396,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (396,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩,
   ⟨360, .base 0x01013703, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨364, .base 0x07813783, .LOAD (120,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (120,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨368, .base 0x00f70733, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨372, .base 0x0d010793, .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨376, .base 0x0d013023, .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨380, .base 0x00074883, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1)⟩,
   ⟨384, .base 0x01178023, .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1), .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1)⟩,
   ⟨388, .base 0x00170713, .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨392, .base 0x00178793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨396, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨400, .base 0xfe0816e3, .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨404, .base 0x0d010513, .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨408, .base 0x0c010593, .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨412, .base 0x0c810613, .ITYPE (200,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (200,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨416, .base 0xb70ea0ef, .JAL (2007920,LeanRV64D.regidx.Regidx 1), .JAL (2007920,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨420, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨424, .base 0x0c010593, .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨428, .base 0x1d010613, .ITYPE (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩]

def block3 : List Site :=
  [⟨432, .base 0xc61f20ef, .JAL (2042976,LeanRV64D.regidx.Regidx 1), .JAL (2042976,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨436, .base 0x1d013703, .LOAD (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨440, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨444, .base 0x04570e63, .BTYPE (92,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BEQ), .BTYPE (92,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BEQ)⟩,
   ⟨448, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨452, .base 0x01813583, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨456, .base 0x0005b783, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨460, .base 0x54853803, .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨464, .base 0x030787b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨468, .base 0x00e787b3, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨472, .base 0x00679793, .SHIFTIOP (6,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (6,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨476, .base 0x55053803, .LOAD (1360,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1360,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨480, .base 0x010787b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨484, .base 0x00a787b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨488, .base 0x0007b803, .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨492, .base 0x00385813, .SHIFTIOP (3,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (3,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨496, .base 0x00387813, .ITYPE (3,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (3,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨500, .base 0x09013423, .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨504, .base 0x1c800893, .ITYPE (456,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (456,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨508, .base 0x03170733, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨512, .base 0x54053783, .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨516, .base 0x00f70733, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨520, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨524, .base 0x00873783, .LOAD (8,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨528, .base 0x0047f793, .ITYPE (4,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (4,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨532, .base 0x00079663, .BTYPE (12,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (12,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨536, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨540, .base 0x07013023, .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨544, .base 0x07013703, .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨548, .base 0x06013783, .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨552, .base 0x00f76733, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR)⟩,
   ⟨556, .base 0x0c070263, .BTYPE (196,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ), .BTYPE (196,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ)⟩,
   ⟨560, .base 0x02013503, .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨564, .base 0x00853703, .LOAD (8,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨568, .base 0x01053783, .LOAD (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨572, .base 0x00f70733, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩]

def block4 : List Site :=
  [⟨576, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨580, .base 0x1ee13423, .STORE (488,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (488,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨584, .base 0x08013703, .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨588, .base 0x05f70713, .ITYPE (95,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (95,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨592, .base 0xff877713, .ITYPE (4088,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI), .ITYPE (4088,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI)⟩,
   ⟨596, .base 0x1ce13c23, .STORE (472,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (472,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨600, .base 0x01400813, .ITYPE (20,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (20,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨604, .base 0x1f013023, .STORE (480,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (480,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨608, .base 0x1d810593, .ITYPE (472,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (472,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨612, .base 0xe8cea0ef, .JAL (2008716,LeanRV64D.regidx.Regidx 1), .JAL (2008716,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨616, .base 0x08051c63, .BTYPE (152,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.BNE), .BTYPE (152,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.BNE)⟩,
   ⟨620, .base 0x1e813703, .LOAD (488,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (488,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨624, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨628, .base 0x01073823, .STORE (16,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (16,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨632, .base 0x08813803, .LOAD (136,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (136,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨636, .base 0x01073c23, .STORE (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨640, .base 0x08013803, .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨644, .base 0x03073023, .STORE (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨648, .base 0x04813803, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨652, .base 0x03073423, .STORE (40,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (40,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨656, .base 0x05013803, .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨660, .base 0x03073823, .STORE (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨664, .base 0x07013803, .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨668, .base 0x05073023, .STORE (64,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (64,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨672, .base 0x00080663, .BTYPE (12,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (12,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨676, .base 0x06813883, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨680, .base 0x03173c23, .STORE (56,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (56,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨684, .base 0x06013803, .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨688, .base 0x05073823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨692, .base 0x00080663, .BTYPE (12,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (12,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨696, .base 0x05813883, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨700, .base 0x05173423, .STORE (72,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (72,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨704, .base 0x00070793, .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨708, .base 0x05878793, .ITYPE (88,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (88,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨712, .base 0x0d010713, .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨716, .base 0x08013803, .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩]

def block5 : List Site :=
  [⟨720, .base 0x00074883, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1)⟩,
   ⟨724, .base 0x01178023, .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1), .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1)⟩,
   ⟨728, .base 0x00170713, .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨732, .base 0x00178793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨736, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨740, .base 0xfe0816e3, .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨744, .base 0x00100813, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨748, .base 0x0080006f, .JAL (8,LeanRV64D.regidx.Regidx 0), .JAL (8,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨752, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨756, .base 0x02813683, .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨760, .base 0x0106b023, .STORE (0,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 13,8), .STORE (0,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 13,8)⟩,
   ⟨764, .base 0x00000513, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨768, .base 0x00813083, .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8)⟩,
   ⟨772, .base 0x1f010113, .ITYPE (496,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (496,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨776, .base 0x00008067, .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0), .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0)⟩]

theorem blocks : sites = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 := rfl

end Libp2p.RpcPartial.RISCV64
