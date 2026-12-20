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
theorem decode2 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨160, .base 0x10050663, .BTYPE (268,r 0,r 10,.BEQ), .BTYPE (268,r 0,r 10,.BEQ)⟩,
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
     ⟨236, .base 0x0022f293, .ITYPE (2,r 5,r 5,.ANDI), .ITYPE (2,r 5,r 5,.ANDI)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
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
