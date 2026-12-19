import Models.ConnTeardownRISCV64
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.RISCV64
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
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x030686b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply1 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x030888b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply2 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x03180833 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply3 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x02f686b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply4 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x031787b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply5 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x02f80833 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply6 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x02e686b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

def block0 : List Site :=
  [⟨0, .base 0xf1010113, .ITYPE (3856,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (3856,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8), .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8), .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8), .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨16, .base 0x0006b683, .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨20, .base 0x02d13023, .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨24, .base 0x0005b703, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨28, .base 0x02e13423, .STORE (40,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (40,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨32, .base 0x0085b703, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨36, .base 0x02e13823, .STORE (48,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (48,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨40, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨44, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨48, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨52, .base 0x5f073683, .LOAD (1520,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (1520,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨56, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨60, .base 0x12568663, .BTYPE (300,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 13,.BEQ), .BTYPE (300,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 13,.BEQ)⟩,
   ⟨64, .base 0x04d13c23, .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨68, .base 0x52053783, .LOAD (1312,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1312,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨72, .base 0x17000813, .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨76, .base 0x030686b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨80, .base 0x00f686b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨84, .base 0x04d13023, .STORE (64,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨88, .base 0x00a686b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨92, .base 0x1386b803, .LOAD (312,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (312,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨96, .base 0x05013423, .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨100, .base 0x1206b803, .LOAD (288,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (288,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨104, .base 0x05013823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨108, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨112, .base 0x07013023, .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨116, .base 0x5f080813, .ITYPE (1520,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1520,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨120, .base 0x07013423, .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨124, .base 0x5f873803, .LOAD (1528,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1528,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨128, .base 0x0b013823, .STORE (176,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (176,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨132, .base 0x60873803, .LOAD (1544,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1544,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨136, .base 0x0b013c23, .STORE (184,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (184,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨140, .base 0x5b873803, .LOAD (1464,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1464,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩]

def block1 : List Site :=
  [⟨144, .base 0x0d013023, .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨148, .base 0x0186b803, .LOAD (24,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨152, .base 0x09013023, .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨156, .base 0x0606b803, .LOAD (96,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨160, .base 0x09013423, .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨164, .base 0x0686b803, .LOAD (104,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨168, .base 0x09013823, .STORE (144,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (144,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨172, .base 0x0006b803, .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨176, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨180, .base 0x05813883, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨184, .base 0x0108e8b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR)⟩,
   ⟨188, .base 0x0f113023, .STORE (224,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (224,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨192, .base 0x02085813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨196, .base 0x09013c23, .STORE (152,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (152,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨200, .base 0x00700813, .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨204, .base 0x0f013423, .STORE (232,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (232,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨208, .base 0xfff00813, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨212, .base 0x0b013423, .STORE (168,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (168,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨216, .base 0x0706b883, .LOAD (112,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨220, .base 0x0b113023, .STORE (160,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (160,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨224, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨228, .base 0x07013823, .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨232, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨236, .base 0x00588c63, .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨240, .base 0x17000813, .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨244, .base 0x030888b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨248, .base 0x00f888b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD)⟩,
   ⟨252, .base 0x07888893, .ITYPE (120,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (120,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨256, .base 0x07113823, .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨260, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨264, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨268, .base 0x0206b803, .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨272, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨276, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨280, .base 0x04587063, .BTYPE (64,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (64,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩,
   ⟨284, .base 0x0386b803, .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩]

def block2 : List Site :=
  [⟨288, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨292, .base 0x02580a63, .BTYPE (52,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (52,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨296, .base 0x0b800893, .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨300, .base 0x03180833, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨304, .base 0x53053883, .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨308, .base 0x01180833, .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨312, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨316, .base 0x00a80833, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨320, .base 0x05083883, .LOAD (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨324, .base 0x0d113423, .STORE (200,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (200,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨328, .base 0x05883883, .LOAD (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨332, .base 0x0d113823, .STORE (208,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (208,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨336, .base 0x04883883, .LOAD (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨340, .base 0x0d113c23, .STORE (216,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (216,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨344, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨348, .base 0x01813603, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨352, .base 0xbc0ff0ef, .JAL (2094016,LeanRV64D.regidx.Regidx 1), .JAL (2094016,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨356, .base 0xec5ff06f, .JAL (2096836,LeanRV64D.regidx.Regidx 0), .JAL (2096836,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨360, .base 0x01073683, .LOAD (16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨364, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨368, .base 0x12568063, .BTYPE (288,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 13,.BEQ), .BTYPE (288,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 13,.BEQ)⟩,
   ⟨372, .base 0xfff00793, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨376, .base 0x00f73823, .STORE (16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨380, .base 0x04d13023, .STORE (64,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨384, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨388, .base 0x05013423, .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨392, .base 0x0b800793, .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨396, .base 0x02f686b3, .MUL (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨400, .base 0x53053783, .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨404, .base 0x00f686b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨408, .base 0x00a686b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨412, .base 0x02d13c23, .STORE (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨416, .base 0x0086b783, .LOAD (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨420, .base 0x69000893, .ITYPE (1680,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (1680,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨424, .base 0x031787b3, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨428, .base 0x51053883, .LOAD (1296,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1296,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8)⟩]

def block3 : List Site :=
  [⟨432, .base 0x011787b3, .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨436, .base 0x15079a63, .BTYPE (340,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (340,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨440, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨444, .base 0x05010613, .ITYPE (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨448, .base 0xa60f10ef, .JAL (2036320,LeanRV64D.regidx.Regidx 1), .JAL (2036320,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨452, .base 0x05013683, .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨456, .base 0x06068c63, .BTYPE (120,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 13,.BEQ), .BTYPE (120,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 13,.BEQ)⟩,
   ⟨460, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨464, .base 0x03813703, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨468, .base 0x51053783, .LOAD (1296,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1296,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨472, .base 0x00068813, .ITYPE (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨476, .base 0x40f80833, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SUB), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SUB)⟩,
   ⟨480, .base 0x000d97b7, .UTYPE (217,LeanRV64D.regidx.Regidx 15,.LUI), .UTYPE (217,LeanRV64D.regidx.Regidx 15,.LUI)⟩,
   ⟨484, .base 0xfd978793, .ITYPE (4057,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (4057,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨488, .base 0x00d79793, .SHIFTIOP (13,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (13,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨492, .base 0xfb278793, .ITYPE (4018,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (4018,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨496, .base 0x02f80833, .MUL (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨500, .base 0x01b81813, .SHIFTIOP (27,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (27,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨504, .base 0x02085813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨508, .base 0x01073423, .STORE (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨512, .base 0x00a686b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨516, .base 0x0086b783, .LOAD (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨520, .base 0x0017f793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨524, .base 0x04873803, .LOAD (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨528, .base 0xffe87813, .ITYPE (4094,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (4094,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨532, .base 0x00f86833, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR)⟩,
   ⟨536, .base 0x05073423, .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨540, .base 0x0306b783, .LOAD (48,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨544, .base 0x06f73023, .STORE (96,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (96,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨548, .base 0x0386b783, .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨552, .base 0x06f73423, .STORE (104,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (104,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨556, .base 0x0206b783, .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨560, .base 0x06f73823, .STORE (112,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (112,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨564, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨568, .base 0xde9f50ef, .JAL (2055656,LeanRV64D.regidx.Regidx 1), .JAL (2055656,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨572, .base 0x0cc0006f, .JAL (204,LeanRV64D.regidx.Regidx 0), .JAL (204,LeanRV64D.regidx.Regidx 0)⟩]

def block4 : List Site :=
  [⟨576, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨580, .base 0x02013683, .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨584, .base 0x04d13423, .STORE (72,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨588, .base 0x54853683, .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨592, .base 0x04d13823, .STORE (80,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨596, .base 0x04013703, .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨600, .base 0x02e686b3, .MUL (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨604, .base 0x00669693, .SHIFTIOP (6,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.SLLI), .SHIFTIOP (6,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.SLLI)⟩,
   ⟨608, .base 0x55053703, .LOAD (1360,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (1360,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨612, .base 0x00e686b3, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨616, .base 0x04d13c23, .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨620, .base 0x54053703, .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨624, .base 0x06e13023, .STORE (96,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨628, .base 0x03813703, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨632, .base 0x40a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.SUB), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.SUB)⟩,
   ⟨636, .base 0x06e13423, .STORE (104,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨640, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨644, .base 0x01813603, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨648, .base 0xe98ff0ef, .JAL (2094744,LeanRV64D.regidx.Regidx 1), .JAL (2094744,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨652, .base 0x07c0006f, .JAL (124,LeanRV64D.regidx.Regidx 0), .JAL (124,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨656, .base 0x00873683, .LOAD (8,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨660, .base 0x00068793, .ITYPE (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨664, .base 0x0017f793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨668, .base 0x06078663, .BTYPE (108,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (108,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨672, .base 0x00068793, .ITYPE (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨676, .base 0x1007f793, .ITYPE (256,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (256,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨680, .base 0x06079063, .BTYPE (96,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (96,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨684, .base 0x1006e693, .ITYPE (256,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ORI), .ITYPE (256,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ORI)⟩,
   ⟨688, .base 0x00d73423, .STORE (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 14,8), .STORE (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨692, .base 0x02000793, .ITYPE (32,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (32,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨696, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨700, .base 0x00900793, .ITYPE (9,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (9,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨704, .base 0x04f13423, .STORE (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨708, .base 0x01813503, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨712, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨716, .base 0xe25eb0ef, .JAL (2014756,LeanRV64D.regidx.Regidx 1), .JAL (2014756,LeanRV64D.regidx.Regidx 1)⟩]

def block5 : List Site :=
  [⟨720, .base 0x02051c63, .BTYPE (56,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.BNE), .BTYPE (56,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.BNE)⟩,
   ⟨724, .base 0x01813683, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨728, .base 0x0086b783, .LOAD (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨732, .base 0x0106b803, .LOAD (16,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨736, .base 0x00f686b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨740, .base 0x010686b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADD)⟩,
   ⟨744, .base 0xfe068693, .ITYPE (4064,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADDI), .ITYPE (4064,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADDI)⟩,
   ⟨748, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨752, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨756, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨760, .base 0x01873783, .LOAD (24,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨764, .base 0x00f6b823, .STORE (16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,8), .STORE (16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,8)⟩,
   ⟨768, .base 0x02813783, .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨772, .base 0x00f6bc23, .STORE (24,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,8), .STORE (24,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,8)⟩,
   ⟨776, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨780, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨784, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨788, .base 0x08073783, .LOAD (128,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨792, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨796, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨800, .base 0xb01eb0ef, .JAL (2013952,LeanRV64D.regidx.Regidx 1), .JAL (2013952,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨804, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨808, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨812, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨816, .base 0x00000793, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨820, .base 0x08f73023, .STORE (128,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (128,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨824, .base 0x08f73423, .STORE (136,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (136,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨828, .base 0x08f73c23, .STORE (152,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (152,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨832, .base 0x64f73c23, .STORE (1624,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (1624,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨836, .base 0x00000513, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨840, .base 0x00813083, .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8)⟩,
   ⟨844, .base 0x0f010113, .ITYPE (240,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (240,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨848, .base 0x00008067, .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0), .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0)⟩]

theorem blocks : sites = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 := rfl

end Libp2p.ConnTeardown.RISCV64
