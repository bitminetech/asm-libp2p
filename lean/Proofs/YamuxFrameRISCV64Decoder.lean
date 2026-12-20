import Models.YamuxFrameRISCV64
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.RISCV64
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
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x030888b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply1 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x030888b3 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

theorem decodeMultiply2 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x03180833 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

def block0 : List Site :=
  [⟨0, .base 0xf0010113, .ITYPE (3840,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (3840,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8), .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8), .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8), .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨16, .base 0x02d13023, .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨20, .base 0x02b13c23, .STORE (56,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨24, .base 0x0005b703, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨28, .base 0x02e13823, .STORE (48,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (48,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨32, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨36, .base 0x59873883, .LOAD (1432,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1432,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨40, .base 0x00088793, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨44, .base 0x0ff7f793, .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨48, .base 0x3a079263, .BTYPE (932,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (932,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨52, .base 0x00088793, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨56, .base 0x0087d793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩,
   ⟨60, .base 0x0ff7f793, .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨64, .base 0x06f13423, .STORE (104,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨68, .base 0x00088793, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨72, .base 0x0107d793, .SHIFTIOP (16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩,
   ⟨76, .base 0x0ff7f793, .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨80, .base 0x00879793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨84, .base 0x00088813, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨88, .base 0x01885813, .SHIFTIOP (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨92, .base 0x0ff87813, .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨96, .base 0x0107e7b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR)⟩,
   ⟨100, .base 0x06f13823, .STORE (112,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨104, .base 0x00088793, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨108, .base 0x0207d793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩,
   ⟨112, .base 0x0ff7f793, .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨116, .base 0x00879793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨120, .base 0x00088813, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨124, .base 0x02885813, .SHIFTIOP (40,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (40,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨128, .base 0x0ff87813, .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨132, .base 0x0107e7b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR)⟩,
   ⟨136, .base 0x00879793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨140, .base 0x00088813, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI)⟩]

def block1 : List Site :=
  [⟨144, .base 0x03085813, .SHIFTIOP (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (48,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨148, .base 0x0ff87813, .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨152, .base 0x0107e7b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR)⟩,
   ⟨156, .base 0x00879793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨160, .base 0x00088813, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨164, .base 0x03885813, .SHIFTIOP (56,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (56,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨168, .base 0x0107e7b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR)⟩,
   ⟨172, .base 0x04f13423, .STORE (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨176, .base 0x5a073883, .LOAD (1440,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1440,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨180, .base 0x00088793, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨184, .base 0x0ff7f793, .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨188, .base 0x00879793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨192, .base 0x00088813, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨196, .base 0x00885813, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨200, .base 0x0ff87813, .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨204, .base 0x0107e7b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR)⟩,
   ⟨208, .base 0x00879793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨212, .base 0x00088813, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨216, .base 0x01085813, .SHIFTIOP (16,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (16,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨220, .base 0x0ff87813, .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨224, .base 0x0107e7b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR)⟩,
   ⟨228, .base 0x00879793, .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (8,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨232, .base 0x00088813, .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨236, .base 0x01885813, .SHIFTIOP (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (24,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨240, .base 0x0ff87813, .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (255,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨244, .base 0x0107e7b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.OR)⟩,
   ⟨248, .base 0x02f13423, .STORE (40,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (40,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨252, .base 0x06813803, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨256, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨260, .base 0x22580a63, .BTYPE (564,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (564,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨264, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨268, .base 0x2c587463, .BTYPE (712,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (712,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩,
   ⟨272, .base 0x04813783, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨276, .base 0x2c078063, .BTYPE (704,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (704,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨280, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨284, .base 0x05013023, .STORE (64,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩]

def block2 : List Site :=
  [⟨288, .base 0x07013783, .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨292, .base 0x0017f793, .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (1,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨296, .base 0x00100813, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨300, .base 0x40f80833, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SUB), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SUB)⟩,
   ⟨304, .base 0x05013823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨308, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨312, .base 0x05810613, .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨316, .base 0xe45f00ef, .JAL (2035268,LeanRV64D.regidx.Regidx 1), .JAL (2035268,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨320, .base 0x05813783, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨324, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨328, .base 0x28578663, .BTYPE (652,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (652,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨332, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨336, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨340, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨344, .base 0x07013803, .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨348, .base 0x5d073423, .STORE (1480,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (1480,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨352, .base 0x1a078e63, .BTYPE (444,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ), .BTYPE (444,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BEQ)⟩,
   ⟨356, .base 0x05810593, .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨360, .base 0x06010613, .ITYPE (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨364, .base 0xc34ef0ef, .JAL (2028596,LeanRV64D.regidx.Regidx 1), .JAL (2028596,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨368, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨372, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨376, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨380, .base 0x06013683, .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨384, .base 0x5ad73c23, .STORE (1464,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 14,8), .STORE (1464,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨388, .base 0x05813783, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨392, .base 0x00a787b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨396, .base 0x02813803, .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨400, .base 0x06813883, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨404, .base 0x00089e63, .BTYPE (28,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BNE), .BTYPE (28,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.BNE)⟩,
   ⟨408, .base 0x0487b883, .LOAD (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨412, .base 0x0108f463, .BTYPE (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,.BGEU), .BTYPE (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,.BGEU)⟩,
   ⟨416, .base 0x2340006f, .JAL (564,LeanRV64D.regidx.Regidx 0), .JAL (564,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨420, .base 0x5d073023, .STORE (1472,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (1472,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨424, .base 0x24081063, .BTYPE (576,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (576,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨428, .base 0x0100006f, .JAL (16,LeanRV64D.regidx.Regidx 0), .JAL (16,LeanRV64D.regidx.Regidx 0)⟩]

def block3 : List Site :=
  [⟨432, .base 0x0407b883, .LOAD (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨436, .base 0x010888b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD)⟩,
   ⟨440, .base 0x0517b023, .STORE (64,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,8), .STORE (64,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 15,8)⟩,
   ⟨444, .base 0x05813783, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨448, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨452, .base 0x00a787b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨456, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨460, .base 0x0f013823, .STORE (240,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (240,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨464, .base 0x00100813, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨468, .base 0x0f013c23, .STORE (248,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (248,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨472, .base 0x0007b803, .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨476, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨480, .base 0x00d86833, .RTYPE (LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR), .RTYPE (LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR)⟩,
   ⟨484, .base 0x0f013023, .STORE (224,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (224,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨488, .base 0x00700813, .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨492, .base 0x0f013423, .STORE (232,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (232,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨496, .base 0x5c873803, .LOAD (1480,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1480,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨500, .base 0x00887813, .ITYPE (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (8,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨504, .base 0x10080a63, .BTYPE (276,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (276,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨508, .base 0x04d13c23, .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨512, .base 0x00078693, .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,.ADDI)⟩,
   ⟨516, .base 0x1386b803, .LOAD (312,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (312,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨520, .base 0x05013423, .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨524, .base 0x1206b803, .LOAD (288,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (288,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨528, .base 0x05013823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨532, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨536, .base 0x07013023, .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨540, .base 0x5f080813, .ITYPE (1520,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1520,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨544, .base 0x07013423, .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨548, .base 0x5f873803, .LOAD (1528,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1528,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨552, .base 0x0b013823, .STORE (176,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (176,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨556, .base 0x60873803, .LOAD (1544,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1544,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨560, .base 0x0b013c23, .STORE (184,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (184,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨564, .base 0x0186b803, .LOAD (24,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨568, .base 0x09013023, .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨572, .base 0x0606b803, .LOAD (96,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩]

def block4 : List Site :=
  [⟨576, .base 0x09013423, .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨580, .base 0x0686b803, .LOAD (104,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨584, .base 0x09013823, .STORE (144,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (144,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨588, .base 0x0006b803, .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨592, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨596, .base 0x02085813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨600, .base 0x09013c23, .STORE (152,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (152,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨604, .base 0xfff00813, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨608, .base 0x0d013023, .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨612, .base 0x0786b883, .LOAD (120,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (120,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨616, .base 0x0b113423, .STORE (168,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (168,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨620, .base 0x52053783, .LOAD (1312,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1312,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨624, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨628, .base 0x00588c63, .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨632, .base 0x17000813, .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨636, .base 0x030888b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨640, .base 0x00f888b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD)⟩,
   ⟨644, .base 0x07088893, .ITYPE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨648, .base 0x07113423, .STORE (104,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨652, .base 0x0706b883, .LOAD (112,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨656, .base 0x0b113023, .STORE (160,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (160,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨660, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨664, .base 0x07013823, .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨668, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨672, .base 0x00588c63, .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨676, .base 0x17000813, .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨680, .base 0x030888b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨684, .base 0x00f888b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD)⟩,
   ⟨688, .base 0x07888893, .ITYPE (120,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (120,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨692, .base 0x07113823, .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨696, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨700, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨704, .base 0x0206b803, .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨708, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨712, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨716, .base 0x04587063, .BTYPE (64,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (64,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩]

def block5 : List Site :=
  [⟨720, .base 0x0386b803, .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨724, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨728, .base 0x02580a63, .BTYPE (52,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (52,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨732, .base 0x0b800893, .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨736, .base 0x03180833, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨740, .base 0x53053883, .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨744, .base 0x01180833, .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨748, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨752, .base 0x00a80833, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨756, .base 0x05083883, .LOAD (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨760, .base 0x0d113423, .STORE (200,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (200,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨764, .base 0x05883883, .LOAD (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨768, .base 0x0d113823, .STORE (208,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (208,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨772, .base 0x04883883, .LOAD (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨776, .base 0x0d113c23, .STORE (216,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (216,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨780, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨784, .base 0x01813603, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨788, .base 0xd7dfd0ef, .JAL (2088316,LeanRV64D.regidx.Regidx 1), .JAL (2088316,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨792, .base 0x0d00006f, .JAL (208,LeanRV64D.regidx.Regidx 0), .JAL (208,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨796, .base 0xfff00793, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨800, .base 0x5af73c23, .STORE (1464,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (1464,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨804, .base 0x06813803, .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨808, .base 0x0c081063, .BTYPE (192,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (192,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨812, .base 0x02813803, .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨816, .base 0x5d073023, .STORE (1472,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (1472,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨820, .base 0x0b40006f, .JAL (180,LeanRV64D.regidx.Regidx 0), .JAL (180,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨824, .base 0x07013803, .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨828, .base 0x00187813, .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨832, .base 0x0a080463, .BTYPE (168,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (168,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨836, .base 0x5d873803, .LOAD (1496,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1496,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨840, .base 0x00400293, .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨844, .base 0x08587e63, .BTYPE (156,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (156,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩,
   ⟨848, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨852, .base 0x02587e63, .BTYPE (60,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (60,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩,
   ⟨856, .base 0x00081e63, .BTYPE (28,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (28,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨860, .base 0x5e073883, .LOAD (1504,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1504,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8)⟩]

def block6 : List Site :=
  [⟨864, .base 0x0208d893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI)⟩,
   ⟨868, .base 0x02089893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI)⟩,
   ⟨872, .base 0x00f8e8b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR)⟩,
   ⟨876, .base 0x5f173023, .STORE (1504,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (1504,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨880, .base 0x0580006f, .JAL (88,LeanRV64D.regidx.Regidx 0), .JAL (88,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨884, .base 0x5e073883, .LOAD (1504,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1504,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨888, .base 0x02089893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI)⟩,
   ⟨892, .base 0x0208d893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI)⟩,
   ⟨896, .base 0x02079793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨900, .base 0x00f8e8b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR)⟩,
   ⟨904, .base 0x5f173023, .STORE (1504,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (1504,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨908, .base 0x03c0006f, .JAL (60,LeanRV64D.regidx.Regidx 0), .JAL (60,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨912, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨916, .base 0x00581e63, .BTYPE (28,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (28,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨920, .base 0x5e873883, .LOAD (1512,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1512,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨924, .base 0x0208d893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI)⟩,
   ⟨928, .base 0x02089893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI)⟩,
   ⟨932, .base 0x00f8e8b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR)⟩,
   ⟨936, .base 0x5f173423, .STORE (1512,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (1512,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨940, .base 0x01c0006f, .JAL (28,LeanRV64D.regidx.Regidx 0), .JAL (28,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨944, .base 0x5e873883, .LOAD (1512,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1512,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨948, .base 0x02089893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SLLI)⟩,
   ⟨952, .base 0x0208d893, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.SRLI)⟩,
   ⟨956, .base 0x02079793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨960, .base 0x00f8e8b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.OR)⟩,
   ⟨964, .base 0x5f173423, .STORE (1512,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (1512,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨968, .base 0x00180813, .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨972, .base 0x5d073c23, .STORE (1496,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (1496,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨976, .base 0x0180006f, .JAL (24,LeanRV64D.regidx.Regidx 0), .JAL (24,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨980, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨984, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨988, .base 0x01813603, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨992, .base 0x02013683, .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨996, .base 0x8bdf00ef, .JAL (2033852,LeanRV64D.regidx.Regidx 1), .JAL (2033852,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨1000, .base 0x00000513, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨1004, .base 0x00813083, .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8)⟩]

def block7 : List Site :=
  [⟨1008, .base 0x10010113, .ITYPE (256,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (256,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨1012, .base 0x00008067, .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0), .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0)⟩]

theorem blocks : sites = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 := rfl

end Libp2p.YamuxFrame.RISCV64
