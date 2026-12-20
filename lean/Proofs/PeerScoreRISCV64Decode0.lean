import Models.PeerScoreRISCV64
import Proofs.RISCV64LinuxRAM

namespace Libp2p.PeerScore.RISCV64
private abbrev r : BitVec 5 → LeanRV64D.regidx := .Regidx
private abbrev fr : BitVec 5 → LeanRV64D.fregidx := .Fregidx
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.YamuxHeader.RISCV64 (encodingAt decodeAt)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decode0 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨0, .base 0xf5010113, .ITYPE (3920,r 2,r 2,.ADDI), .ITYPE (3920,r 2,r 2,.ADDI)⟩,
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
     ⟨76, .base 0xf2000053, .F_UN_F_TYPE_D (r 0,fr 0,.FMV_D_X), .F_UN_F_TYPE_D (r 0,fr 0,.FMV_D_X)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
  have dbl : (haveDoubleFPU ()).run m = .ok true m := by
    simp only [haveDoubleFPU, run_bind, double, noIntFP, run_pure, Bool.true_or]
  have dyn (b : BitVec 3) (h : b = 7) : (encdec_rounding_mode_backwards b).run m = .ok .RM_DYN m := by
    subst b
    rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Libp2p.YamuxHeader.RISCV64.Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      _compressed, landingPads, _multiplyEnabled, _multiplyOnly, Bool.true_or, pause_enabled, double, noIntFP, dbl, validDoubleRegs, dyn _ rfl, ↓reduceIte]
    try rfl

end Libp2p.PeerScore.RISCV64
