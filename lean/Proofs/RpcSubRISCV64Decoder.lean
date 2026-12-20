import Models.RpcSubRISCV64
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcSub.RISCV64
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
  [⟨0, .base 0xd8010113, .ITYPE (3456,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (3456,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8), .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8), .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨12, .base 0x00b13c23, .STORE (24,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8), .STORE (24,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨16, .base 0x02c13023, .STORE (32,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8), .STORE (32,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨20, .base 0x02d13423, .STORE (40,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (40,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨24, .base 0x0005b783, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨28, .base 0x53053703, .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨32, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨36, .base 0x00078813, .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨40, .base 0x0b800893, .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨44, .base 0x03180833, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨48, .base 0x01070733, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨52, .base 0x00073803, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨56, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨60, .base 0x00f86833, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR)⟩,
   ⟨64, .base 0x03013823, .STORE (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨68, .base 0x0085b703, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨72, .base 0x02e13c23, .STORE (56,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨76, .base 0x0105b783, .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨80, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨84, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨88, .base 0x05013423, .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨92, .base 0x05013823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨96, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨100, .base 0x09013023, .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨104, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨108, .base 0x03813703, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨112, .base 0x00e50533, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ADD)⟩,
   ⟨116, .base 0xff857513, .ITYPE (4088,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ANDI), .ITYPE (4088,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ANDI)⟩,
   ⟨120, .base 0x00777713, .ITYPE (7,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI), .ITYPE (7,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI)⟩,
   ⟨124, .base 0x08e13823, .STORE (144,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (144,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨128, .base 0x04013783, .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨132, .base 0x08f13c23, .STORE (152,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (152,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨136, .base 0x09010593, .ITYPE (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨140, .base 0xde4fa0ef, .JAL (2074084,LeanRV64D.regidx.Regidx 1), .JAL (2074084,LeanRV64D.regidx.Regidx 1)⟩]

def block1 : List Site :=
  [⟨144, .base 0x09013703, .LOAD (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (144,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨148, .base 0x0a070263, .BTYPE (164,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ), .BTYPE (164,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ)⟩,
   ⟨152, .base 0x00100293, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨156, .base 0x30571063, .BTYPE (768,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (768,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨160, .base 0x03813703, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨164, .base 0x04013783, .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨168, .base 0x0b813803, .LOAD (184,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (184,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨172, .base 0x410787b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SUB), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SUB)⟩,
   ⟨176, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨180, .base 0x00e80833, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨184, .base 0x03013c23, .STORE (56,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨188, .base 0x09813783, .LOAD (152,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (152,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨192, .base 0x0a013803, .LOAD (160,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (160,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨196, .base 0x0a813883, .LOAD (168,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (168,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨200, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨204, .base 0x02579063, .BTYPE (32,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (32,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨208, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨212, .base 0xf8581ae3, .BTYPE (8084,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (8084,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨216, .base 0x01170733, .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨220, .base 0x06e13c23, .STORE (120,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨224, .base 0x0b013883, .LOAD (176,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (176,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨228, .base 0x09113023, .STORE (128,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (128,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨232, .base 0xf81ff06f, .JAL (2097024,LeanRV64D.regidx.Regidx 0), .JAL (2097024,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨236, .base 0xf6081ee3, .BTYPE (8060,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (8060,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨240, .base 0x00100293, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨244, .base 0x00579a63, .BTYPE (20,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (20,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨248, .base 0x00088463, .BTYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨252, .base 0x00100893, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨256, .base 0x05113423, .STORE (72,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨260, .base 0xf65ff06f, .JAL (2096996,LeanRV64D.regidx.Regidx 0), .JAL (2096996,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨264, .base 0xf60880e3, .BTYPE (8032,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (8032,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨268, .base 0x00300293, .ITYPE (3,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (3,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨272, .base 0x00579863, .BTYPE (16,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (16,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨276, .base 0x01800893, .ITYPE (24,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (24,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨280, .base 0x05113823, .STORE (80,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨284, .base 0xf4dff06f, .JAL (2096972,LeanRV64D.regidx.Regidx 0), .JAL (2096972,LeanRV64D.regidx.Regidx 0)⟩]

def block2 : List Site :=
  [⟨288, .base 0x00400293, .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨292, .base 0xf45792e3, .BTYPE (8004,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (8004,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨296, .base 0x05013883, .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨300, .base 0x0108e893, .ITYPE (16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ORI), .ITYPE (16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ORI)⟩,
   ⟨304, .base 0x05113823, .STORE (80,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨308, .base 0xf35ff06f, .JAL (2096948,LeanRV64D.regidx.Regidx 0), .JAL (2096948,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨312, .base 0x08013803, .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨316, .base 0x26080063, .BTYPE (608,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (608,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨320, .base 0x10100293, .ITYPE (257,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (257,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨324, .base 0x24587c63, .BTYPE (600,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (600,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩,
   ⟨328, .base 0x01013703, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨332, .base 0x07813783, .LOAD (120,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (120,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨336, .base 0x00f70733, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨340, .base 0x0d010793, .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨344, .base 0x0d013023, .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨348, .base 0x00074883, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1)⟩,
   ⟨352, .base 0x01178023, .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1), .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1)⟩,
   ⟨356, .base 0x00170713, .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨360, .base 0x00178793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨364, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨368, .base 0xfe0816e3, .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨372, .base 0x0d010513, .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨376, .base 0x0c010593, .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨380, .base 0x0c810613, .ITYPE (200,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (200,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨384, .base 0xde1ea0ef, .JAL (2010592,LeanRV64D.regidx.Regidx 1), .JAL (2010592,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨388, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨392, .base 0x0c010593, .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (192,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨396, .base 0x1d010613, .ITYPE (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨400, .base 0xed0f30ef, .JAL (2045648,LeanRV64D.regidx.Regidx 1), .JAL (2045648,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨404, .base 0x1d013703, .LOAD (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨408, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨412, .base 0x02571e63, .BTYPE (60,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (60,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨416, .base 0x04813803, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨420, .base 0x1e080c63, .BTYPE (504,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (504,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨424, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨428, .base 0x54053783, .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩]

def block3 : List Site :=
  [⟨432, .base 0x00a787b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨436, .base 0x54853803, .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨440, .base 0x00000713, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨444, .base 0x1e080063, .BTYPE (480,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (480,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨448, .base 0x0007b883, .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨452, .base 0x00088a63, .BTYPE (20,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (20,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨456, .base 0x1c878793, .ITYPE (456,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (456,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨460, .base 0x00170713, .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨464, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨468, .base 0xfe9ff06f, .JAL (2097128,LeanRV64D.regidx.Regidx 0), .JAL (2097128,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨472, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨476, .base 0x01813583, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨480, .base 0x0005b783, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨484, .base 0x54853803, .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1352,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨488, .base 0x030787b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨492, .base 0x00e787b3, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨496, .base 0x00679793, .SHIFTIOP (6,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (6,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨500, .base 0x55053803, .LOAD (1360,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1360,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨504, .base 0x010787b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨508, .base 0x00a787b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨512, .base 0x06f13023, .STORE (96,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨516, .base 0x1c800893, .ITYPE (456,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (456,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨520, .base 0x03170733, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨524, .base 0x54053803, .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1344,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨528, .base 0x01070733, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨532, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨536, .base 0x06e13423, .STORE (104,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨540, .base 0x0007b803, .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨544, .base 0x00187813, .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨548, .base 0x04813883, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨552, .base 0x01181663, .BTYPE (12,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (12,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨556, .base 0x16088863, .BTYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨560, .base 0x0a80006f, .JAL (168,LeanRV64D.regidx.Regidx 0), .JAL (168,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨564, .base 0x03113c23, .STORE (56,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨568, .base 0x02013503, .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨572, .base 0x0b010593, .ITYPE (176,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (176,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩]

def block4 : List Site :=
  [⟨576, .base 0x03010613, .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨580, .base 0xe3cf50ef, .JAL (2053692,LeanRV64D.regidx.Regidx 1), .JAL (2053692,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨584, .base 0x14051c63, .BTYPE (344,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.BNE), .BTYPE (344,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.BNE)⟩,
   ⟨588, .base 0x04813803, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨592, .base 0x0a080463, .BTYPE (168,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (168,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨596, .base 0x1d013803, .LOAD (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (464,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨600, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨604, .base 0x06581663, .BTYPE (108,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (108,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨608, .base 0x06813703, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨612, .base 0x00100893, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨616, .base 0x01173023, .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨620, .base 0x00000893, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨624, .base 0x01173423, .STORE (8,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (8,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨628, .base 0x08013803, .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨632, .base 0x01073823, .STORE (16,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (16,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨636, .base 0x0c813803, .LOAD (200,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (200,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨640, .base 0x01073c23, .STORE (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨644, .base 0x00070793, .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨648, .base 0x02078793, .ITYPE (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨652, .base 0x03500813, .ITYPE (53,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (53,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨656, .base 0x0117b023, .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,8), .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,8)⟩,
   ⟨660, .base 0x00878793, .ITYPE (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨664, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨668, .base 0xfe081ae3, .BTYPE (8180,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (8180,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨672, .base 0x00070793, .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨676, .base 0x02078793, .ITYPE (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨680, .base 0x0d010713, .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (208,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨684, .base 0x08013803, .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (128,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨688, .base 0x00074883, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,true,1)⟩,
   ⟨692, .base 0x01178023, .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1), .STORE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,1)⟩,
   ⟨696, .base 0x00170713, .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨700, .base 0x00178793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨704, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨708, .base 0xfe0816e3, .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (8172,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨712, .base 0x06813703, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨716, .base 0x13873783, .LOAD (312,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (312,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8)⟩]

def block5 : List Site :=
  [⟨720, .base 0x00178793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨724, .base 0x12f73c23, .STORE (312,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (312,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨728, .base 0x06013783, .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨732, .base 0x0007b803, .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨736, .base 0xfe787813, .ITYPE (4071,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (4071,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨740, .base 0x05013883, .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨744, .base 0x01186833, .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR), .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR)⟩,
   ⟨748, .base 0x00186813, .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ORI), .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ORI)⟩,
   ⟨752, .base 0x0107b023, .STORE (0,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,8), .STORE (0,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,8)⟩,
   ⟨756, .base 0x0a80006f, .JAL (168,LeanRV64D.regidx.Regidx 0), .JAL (168,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨760, .base 0x06013503, .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨764, .base 0x00053803, .LOAD (0,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨768, .base 0x00287813, .ITYPE (2,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (2,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨772, .base 0x04080263, .BTYPE (68,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (68,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨776, .base 0x06813583, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨780, .base 0x02813603, .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨784, .base 0x01013683, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨788, .base 0x39868693, .ITYPE (920,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADDI), .ITYPE (920,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 13,.ADDI)⟩,
   ⟨792, .base 0x00000293, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨796, .base 0x00000313, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 6,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 6,.ADDI)⟩,
   ⟨800, .base 0x00000393, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 7,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 7,.ADDI)⟩,
   ⟨804, .base 0x00000713, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨808, .base 0x00000793, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨812, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨816, .base 0x00000893, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨820, .base 0x00000e13, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 28,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 28,.ADDI)⟩,
   ⟨824, .base 0x00000e93, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 29,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 29,.ADDI)⟩,
   ⟨828, .base 0x00000f13, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 30,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 30,.ADDI)⟩,
   ⟨832, .base 0x00000f93, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 31,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 31,.ADDI)⟩,
   ⟨836, .base 0xebcf60ef, .JAL (2057916,LeanRV64D.regidx.Regidx 1), .JAL (2057916,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨840, .base 0x06013503, .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨844, .base 0x06813583, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨848, .base 0x00053703, .LOAD (0,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨852, .base 0x00070793, .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨856, .base 0x0027d793, .SHIFTIOP (2,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (2,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩,
   ⟨860, .base 0x0017f793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩]

def block6 : List Site :=
  [⟨864, .base 0x1285b803, .LOAD (296,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (296,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨868, .base 0x40f80833, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SUB), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SUB)⟩,
   ⟨872, .base 0x1305b423, .STORE (296,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 11,8), .STORE (296,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 11,8)⟩,
   ⟨876, .base 0xfe077713, .ITYPE (4064,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI), .ITYPE (4064,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ANDI)⟩,
   ⟨880, .base 0x00e53023, .STORE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,8), .STORE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,8)⟩,
   ⟨884, .base 0x1385b783, .LOAD (312,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (312,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨888, .base 0xfff78793, .ITYPE (4095,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨892, .base 0x12f5bc23, .STORE (312,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 11,8), .STORE (312,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 11,8)⟩,
   ⟨896, .base 0x0085b703, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨900, .base 0x1205b883, .LOAD (288,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (288,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨904, .base 0x01176733, .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR), .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR)⟩,
   ⟨908, .base 0x01076733, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR)⟩,
   ⟨912, .base 0x00f76733, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.OR)⟩,
   ⟨916, .base 0x00071463, .BTYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨920, .base 0x00e5b023, .STORE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 11,8), .STORE (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 11,8)⟩,
   ⟨924, .base 0x00000513, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨928, .base 0x00813083, .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8)⟩,
   ⟨932, .base 0x28010113, .ITYPE (640,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (640,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨936, .base 0x00008067, .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0), .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0)⟩]

theorem blocks : sites = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 := rfl

end Libp2p.RpcSub.RISCV64
