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
theorem decode1 (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (double : (currentlyEnabled .Ext_D).run m = .ok true m)
    (noIntFP : (currentlyEnabled .Ext_Zdinx).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ ([⟨80, .base 0x398cb283, .LOAD (920,r 25,r 5,false,8), .LOAD (920,r 25,r 5,false,8)⟩,
     ⟨84, .base 0x20028063, .BTYPE (512,r 0,r 5,.BEQ), .BTYPE (512,r 0,r 5,.BEQ)⟩,
     ⟨88, .base 0x41950533, .RTYPE (r 25,r 10,r 10,.SUB), .RTYPE (r 25,r 10,r 10,.SUB)⟩,
     ⟨92, .base 0x08a13023, .STORE (128,r 10,r 2,8), .STORE (128,r 10,r 2,8)⟩,
     ⟨96, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
     ⟨100, .base 0x08010593, .ITYPE (128,r 2,r 11,.ADDI), .ITYPE (128,r 2,r 11,.ADDI)⟩,
     ⟨104, .base 0x08810613, .ITYPE (136,r 2,r 12,.ADDI), .ITYPE (136,r 2,r 12,.ADDI)⟩,
     ⟨108, .base 0xe75fa0ef, .JAL (2076276,r 1), .JAL (2076276,r 1)⟩,
     ⟨112, .base 0x08813503, .LOAD (136,r 2,r 10,false,8), .LOAD (136,r 2,r 10,false,8)⟩,
     ⟨116, .base 0x00050913, .ITYPE (0,r 10,r 18,.ADDI), .ITYPE (0,r 10,r 18,.ADDI)⟩,
     ⟨120, .base 0x00000993, .ITYPE (0,r 0,r 19,.ADDI), .ITYPE (0,r 0,r 19,.ADDI)⟩,
     ⟨124, .base 0x548cba03, .LOAD (1352,r 25,r 20,false,8), .LOAD (1352,r 25,r 20,false,8)⟩,
     ⟨128, .base 0x1349fa63, .BTYPE (308,r 20,r 19,.BGEU), .BTYPE (308,r 20,r 19,.BGEU)⟩,
     ⟨132, .base 0x00098513, .ITYPE (0,r 19,r 10,.ADDI), .ITYPE (0,r 19,r 10,.ADDI)⟩,
     ⟨136, .base 0x08a13823, .STORE (144,r 10,r 2,8), .STORE (144,r 10,r 2,8)⟩,
     ⟨140, .base 0x000c8513, .ITYPE (0,r 25,r 10,.ADDI), .ITYPE (0,r 25,r 10,.ADDI)⟩,
     ⟨144, .base 0x09010593, .ITYPE (144,r 2,r 11,.ADDI), .ITYPE (144,r 2,r 11,.ADDI)⟩,
     ⟨148, .base 0x09810613, .ITYPE (152,r 2,r 12,.ADDI), .ITYPE (152,r 2,r 12,.ADDI)⟩,
     ⟨152, .base 0xd99ff0ef, .JAL (2096536,r 1), .JAL (2096536,r 1)⟩,
     ⟨156, .base 0x09813503, .LOAD (152,r 2,r 10,false,8), .LOAD (152,r 2,r 10,false,8)⟩] : List Site)) : site.encoding.decode.run m = .ok site.instr m := by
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
