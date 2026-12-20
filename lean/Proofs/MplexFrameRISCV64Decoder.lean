import Models.MplexFrameRISCV64
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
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
   ⟨32, .base 0x0105b783, .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨36, .base 0x00100813, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨40, .base 0x01481813, .SHIFTIOP (20,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (20,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨44, .base 0x00180813, .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨48, .base 0x2907fe63, .BTYPE (668,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,.BGEU), .BTYPE (668,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,.BGEU)⟩,
   ⟨52, .base 0x0085b803, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨56, .base 0x01f85813, .SHIFTIOP (31,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (31,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨60, .base 0x28081863, .BTYPE (656,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (656,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨64, .base 0x0085b803, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨68, .base 0x00787813, .ITYPE (7,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (7,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨72, .base 0x00700293, .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨76, .base 0x28580063, .BTYPE (640,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (640,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨80, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨84, .base 0x5cf73023, .STORE (1472,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (1472,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨88, .base 0xfff00893, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨92, .base 0x5b173c23, .STORE (1464,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (1464,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨96, .base 0x00000893, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨100, .base 0x5d173423, .STORE (1480,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8), .STORE (1480,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨104, .base 0x5f073783, .LOAD (1520,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1520,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨108, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨112, .base 0x0085b783, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨116, .base 0x0037d793, .SHIFTIOP (3,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (3,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩,
   ⟨120, .base 0x04f13423, .STORE (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨124, .base 0x00187813, .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI), .ITYPE (1,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ANDI)⟩,
   ⟨128, .base 0x05013823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨132, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨136, .base 0x05810613, .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨140, .base 0xf04f00ef, .JAL (2033412,LeanRV64D.regidx.Regidx 1), .JAL (2033412,LeanRV64D.regidx.Regidx 1)⟩]

def block1 : List Site :=
  [⟨144, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨148, .base 0x0085b783, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨152, .base 0x0077f793, .ITYPE (7,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (7,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨156, .base 0x05813703, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨160, .base 0x04079e63, .BTYPE (92,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE), .BTYPE (92,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.BNE)⟩,
   ⟨164, .base 0x22071463, .BTYPE (552,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (552,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨168, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨172, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨176, .base 0x04e13023, .STORE (64,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨180, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨184, .base 0x05810613, .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨188, .base 0xac4f00ef, .JAL (2032324,LeanRV64D.regidx.Regidx 1), .JAL (2032324,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨192, .base 0x05813703, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨196, .base 0x20071e63, .BTYPE (540,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (540,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨200, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨204, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨208, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨212, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨216, .base 0x0085b783, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨220, .base 0x00578793, .ITYPE (5,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (5,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨224, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨228, .base 0x66070713, .ITYPE (1632,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI), .ITYPE (1632,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADDI)⟩,
   ⟨232, .base 0x04e13423, .STORE (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨236, .base 0x04813503, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨240, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨244, .base 0xeecf00ef, .JAL (2033388,LeanRV64D.regidx.Regidx 1), .JAL (2033388,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨248, .base 0x1e80006f, .JAL (488,LeanRV64D.regidx.Regidx 0), .JAL (488,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨252, .base 0x1e070263, .BTYPE (484,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ), .BTYPE (484,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ)⟩,
   ⟨256, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨260, .base 0x05810593, .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨264, .base 0x06010613, .ITYPE (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨268, .base 0xff5ee0ef, .JAL (2027508,LeanRV64D.regidx.Regidx 1), .JAL (2027508,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨272, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨276, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨280, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨284, .base 0x06013683, .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩]

def block2 : List Site :=
  [⟨288, .base 0x5ad73c23, .STORE (1464,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 14,8), .STORE (1464,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨292, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨296, .base 0x0085b783, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨300, .base 0x0077f793, .ITYPE (7,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI), .ITYPE (7,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ANDI)⟩,
   ⟨304, .base 0x00300293, .ITYPE (3,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (3,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨308, .base 0x0057fc63, .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BGEU), .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BGEU)⟩,
   ⟨312, .base 0x0105b803, .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨316, .base 0x1a081263, .BTYPE (420,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (420,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨320, .base 0xfff00813, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨324, .base 0x5b073c23, .STORE (1464,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (1464,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨328, .base 0x1980006f, .JAL (408,LeanRV64D.regidx.Regidx 0), .JAL (408,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨332, .base 0x00500293, .ITYPE (5,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (5,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨336, .base 0x0057f663, .BTYPE (12,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BGEU), .BTYPE (12,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BGEU)⟩,
   ⟨340, .base 0x00400813, .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨344, .base 0x0080006f, .JAL (8,LeanRV64D.regidx.Regidx 0), .JAL (8,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨348, .base 0x00800813, .ITYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨352, .base 0x5d073423, .STORE (1480,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8), .STORE (1480,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨356, .base 0x0105b803, .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨360, .base 0x16081c63, .BTYPE (376,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE), .BTYPE (376,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.BNE)⟩,
   ⟨364, .base 0x05813783, .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨368, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨372, .base 0x00a787b3, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨376, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨380, .base 0x0f013823, .STORE (240,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (240,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨384, .base 0x00100813, .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨388, .base 0x0f013c23, .STORE (248,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (248,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨392, .base 0x0007b803, .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨396, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨400, .base 0x00d86833, .RTYPE (LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR), .RTYPE (LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.OR)⟩,
   ⟨404, .base 0x0f013023, .STORE (224,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (224,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨408, .base 0x00700813, .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨412, .base 0x0f013423, .STORE (232,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (232,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨416, .base 0x5c873803, .LOAD (1480,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1480,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨420, .base 0x00400293, .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨424, .base 0x10580a63, .BTYPE (276,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (276,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨428, .base 0x04d13c23, .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (88,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩]

def block3 : List Site :=
  [⟨432, .base 0x00078693, .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 13,.ADDI)⟩,
   ⟨436, .base 0x1386b803, .LOAD (312,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (312,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨440, .base 0x05013423, .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨444, .base 0x1206b803, .LOAD (288,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (288,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨448, .base 0x05013823, .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨452, .base 0x03013803, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨456, .base 0x07013023, .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (96,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨460, .base 0x5f080813, .ITYPE (1520,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (1520,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨464, .base 0x07013423, .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨468, .base 0x5f873803, .LOAD (1528,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1528,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨472, .base 0x0b013823, .STORE (176,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (176,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨476, .base 0x60873803, .LOAD (1544,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (1544,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨480, .base 0x0b013c23, .STORE (184,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (184,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨484, .base 0x0186b803, .LOAD (24,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨488, .base 0x09013023, .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (128,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨492, .base 0x0606b803, .LOAD (96,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (96,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨496, .base 0x09013423, .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (136,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨500, .base 0x0686b803, .LOAD (104,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (104,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨504, .base 0x09013823, .STORE (144,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (144,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨508, .base 0x0006b803, .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨512, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨516, .base 0x02085813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SRLI)⟩,
   ⟨520, .base 0x09013c23, .STORE (152,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (152,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨524, .base 0xfff00813, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨528, .base 0x0d013023, .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (192,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨532, .base 0x0786b883, .LOAD (120,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (120,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨536, .base 0x0b113423, .STORE (168,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (168,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨540, .base 0x52053783, .LOAD (1312,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1312,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨544, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨548, .base 0x00588c63, .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨552, .base 0x17000813, .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨556, .base 0x030888b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨560, .base 0x00f888b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD)⟩,
   ⟨564, .base 0x07088893, .ITYPE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨568, .base 0x07113423, .STORE (104,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (104,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨572, .base 0x0706b883, .LOAD (112,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (112,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 17,false,8)⟩]

def block4 : List Site :=
  [⟨576, .base 0x0b113023, .STORE (160,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (160,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨580, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨584, .base 0x07013823, .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨588, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨592, .base 0x00588c63, .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ), .BTYPE (24,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 17,.BEQ)⟩,
   ⟨596, .base 0x17000813, .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (368,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨600, .base 0x030888b3, .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨604, .base 0x00f888b3, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADD)⟩,
   ⟨608, .base 0x07888893, .ITYPE (120,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (120,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨612, .base 0x07113823, .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (112,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨616, .base 0x00000813, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨620, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨624, .base 0x0206b803, .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨628, .base 0xfff80813, .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨632, .base 0x00200293, .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (2,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨636, .base 0x04587063, .BTYPE (64,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU), .BTYPE (64,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BGEU)⟩,
   ⟨640, .base 0x0386b803, .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 16,false,8)⟩,
   ⟨644, .base 0xfff00293, .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨648, .base 0x02580a63, .BTYPE (52,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ), .BTYPE (52,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 16,.BEQ)⟩,
   ⟨652, .base 0x0b800893, .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI), .ITYPE (184,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 17,.ADDI)⟩,
   ⟨656, .base 0x03180833, .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨660, .base 0x53053883, .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (1328,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨664, .base 0x01180833, .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨668, .base 0x07013c23, .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8), .STORE (120,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨672, .base 0x00a80833, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.ADD)⟩,
   ⟨676, .base 0x05083883, .LOAD (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨680, .base 0x0d113423, .STORE (200,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (200,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨684, .base 0x05883883, .LOAD (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (88,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨688, .base 0x0d113823, .STORE (208,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (208,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨692, .base 0x04883883, .LOAD (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 17,false,8)⟩,
   ⟨696, .base 0x0d113c23, .STORE (216,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8), .STORE (216,LeanRV64D.regidx.Regidx 17,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨700, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨704, .base 0x01813603, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨708, .base 0x92dfd0ef, .JAL (2087212,LeanRV64D.regidx.Regidx 1), .JAL (2087212,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨712, .base 0x0180006f, .JAL (24,LeanRV64D.regidx.Regidx 0), .JAL (24,LeanRV64D.regidx.Regidx 0)⟩,
   ⟨716, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩]

def block5 : List Site :=
  [⟨720, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨724, .base 0x01813603, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨728, .base 0x02013683, .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨732, .base 0xd24f00ef, .JAL (2032932,LeanRV64D.regidx.Regidx 1), .JAL (2032932,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨736, .base 0x00000513, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨740, .base 0x00813083, .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8)⟩,
   ⟨744, .base 0x10010113, .ITYPE (256,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (256,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨748, .base 0x00008067, .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0), .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0)⟩]

theorem blocks : sites = block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 := rfl

end Libp2p.MplexFrame.RISCV64
