import Models.ConnCloseRISCV64
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnClose.RISCV64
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
  [⟨0, .base 0xfc010113, .ITYPE (4032,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (4032,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨4, .base 0x00113423, .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8), .STORE (8,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨8, .base 0x00a13823, .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8), .STORE (16,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨12, .base 0x00c13c23, .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8), .STORE (24,LeanRV64D.regidx.Regidx 12,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨16, .base 0x02d13023, .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8), .STORE (32,LeanRV64D.regidx.Regidx 13,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨20, .base 0x02b13c23, .STORE (56,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8), .STORE (56,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 2,8)⟩,
   ⟨24, .base 0x0085b703, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨28, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨32, .base 0x00073783, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8)⟩,
   ⟨36, .base 0x0207d793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩,
   ⟨40, .base 0xfff78793, .ITYPE (4095,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI), .ITYPE (4095,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADDI)⟩,
   ⟨44, .base 0x00600293, .ITYPE (6,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI), .ITYPE (6,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 5,.ADDI)⟩,
   ⟨48, .base 0x0457fe63, .BTYPE (92,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BGEU), .BTYPE (92,LeanRV64D.regidx.Regidx 5,LeanRV64D.regidx.Regidx 15,.BGEU)⟩,
   ⟨52, .base 0x25d0f0ef, .JAL (64092,LeanRV64D.regidx.Regidx 1), .JAL (64092,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨56, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨60, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨64, .base 0x00858593, .ITYPE (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 11,.ADDI), .ITYPE (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 11,.ADDI)⟩,
   ⟨68, .base 0x0005b703, .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨72, .base 0x00a70733, .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 14,.ADD)⟩,
   ⟨76, .base 0x00073783, .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8), .LOAD (0,LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 15,false,8)⟩]

def block1 : List Site :=
  [⟨80, .base 0x02079793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SLLI)⟩,
   ⟨84, .base 0x0207d793, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.SRLI)⟩,
   ⟨88, .base 0x00700813, .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI), .ITYPE (7,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 16,.ADDI)⟩,
   ⟨92, .base 0x02081813, .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI), .SHIFTIOP (32,LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 16,.SLLI)⟩,
   ⟨96, .base 0x010787b3, .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 16,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 15,.ADD)⟩,
   ⟨100, .base 0x00f73023, .STORE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8), .STORE (0,LeanRV64D.regidx.Regidx 15,LeanRV64D.regidx.Regidx 14,8)⟩,
   ⟨104, .base 0x03010613, .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨108, .base 0xd25ff0ef, .JAL (2096420,LeanRV64D.regidx.Regidx 1), .JAL (2096420,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨112, .base 0x01013503, .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8), .LOAD (16,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 10,false,8)⟩,
   ⟨116, .base 0x03813583, .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (56,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨120, .base 0x0085b703, .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 11,LeanRV64D.regidx.Regidx 14,false,8)⟩,
   ⟨124, .base 0x00e50533, .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ADD), .RTYPE (LeanRV64D.regidx.Regidx 14,LeanRV64D.regidx.Regidx 10,LeanRV64D.regidx.Regidx 10,.ADD)⟩,
   ⟨128, .base 0x01813583, .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8), .LOAD (24,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 11,false,8)⟩,
   ⟨132, .base 0x03010613, .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI), .ITYPE (48,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 12,.ADDI)⟩,
   ⟨136, .base 0x018000ef, .JAL (24,LeanRV64D.regidx.Regidx 1), .JAL (24,LeanRV64D.regidx.Regidx 1)⟩,
   ⟨140, .base 0x00000513, .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI), .ITYPE (0,LeanRV64D.regidx.Regidx 0,LeanRV64D.regidx.Regidx 10,.ADDI)⟩,
   ⟨144, .base 0x00813083, .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8), .LOAD (8,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 1,false,8)⟩,
   ⟨148, .base 0x04010113, .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI), .ITYPE (64,LeanRV64D.regidx.Regidx 2,LeanRV64D.regidx.Regidx 2,.ADDI)⟩,
   ⟨152, .base 0x00008067, .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0), .JALR (0,LeanRV64D.regidx.Regidx 1,LeanRV64D.regidx.Regidx 0)⟩]

theorem blocks : sites = block0 ++ block1 := rfl

end Libp2p.ConnClose.RISCV64
