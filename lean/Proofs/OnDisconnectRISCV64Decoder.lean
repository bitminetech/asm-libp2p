import Models.OnDisconnectRISCV64
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnDisconnect.RISCV64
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

def block0 : List Site :=
  [⟨0, .base 0xfa010113, .ITYPE (4000,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (4000,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8), .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8), .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8), .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨16, .base 0x02d13023, .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨20, .base 0x02b13c23, .STORE (56,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨24, .base 0x03010613, .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨28, .base 0xe65fb0ef, .JAL (2080356,LeanRV64D.regidx.Regidx 1), .JAL (2080356,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨32, .base 0x03013703, .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨36, .base 0x06070e63, .BTYPE (124,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ), .BTYPE (124,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BEQ)⟩,
   ⟨40, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨44, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨48, .base 0x00873703, .LOAD (8,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨52, .base 0x69000793, .ITYPE (1680,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (1680,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨56, .base 0x02f70733, .MUL (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,⟨.Low,.Signed,.Signed⟩), .MUL (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,⟨.Low,.Signed,.Signed⟩)⟩,
   ⟨60, .base 0x51053783, .LOAD (1296,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (1296,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨64, .base 0x00f70733, .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨68, .base 0x04e13423, .STORE (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (72,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨72, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨76, .base 0x0005b783, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨80, .base 0x02079793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨84, .base 0x0207d793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩]

def block1 : List Site :=
  [⟨88, .base 0x04f13023, .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (64,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨92, .base 0x00700793, .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨96, .base 0x02f13423, .STORE (40,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8), .STORE (40,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨100, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨104, .base 0x04010593, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨108, .base 0x05010613, .ITYPE (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨112, .base 0x7a1000ef, .JAL (4000,LeanRV64D.regidx.Regidx 1), .JAL (4000,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨116, .base 0x05013703, .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨120, .base 0x00071463, .BTYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (8,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨124, .base 0x04813703, .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (72,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨128, .base 0x02e13823, .STORE (48,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8), .STORE (48,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨132, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨136, .base 0x02810593, .ITYPE (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (40,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨140, .base 0x01813603, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,false,8)⟩,
   ⟨144, .base 0x02013683, .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8), .LOAD (32,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 13,false,8)⟩,
   ⟨148, .base 0x0cc000ef, .JAL (204,LeanRV64D.regidx.Regidx 1), .JAL (204,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨152, .base 0x05013703, .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (80,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨156, .base 0xfc0714e3, .BTYPE (8136,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE), .BTYPE (8136,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 14,.BNE)⟩,
   ⟨160, .base 0x00000513, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨164, .base 0x00813083, .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8)⟩,
   ⟨168, .base 0x06010113, .ITYPE (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (96,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨172, .base 0x00008067, .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0), .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0)⟩]

theorem blocks : sites = block0 ++ block1 := rfl

theorem decodeMultiply0 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x02f70733 : BitVec 32) 14 12)).run m =
      .ok { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed } m := by rfl

end Libp2p.OnDisconnect.RISCV64
