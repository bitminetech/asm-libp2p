import Proofs.ScoreMeshLeaveRISCV64Flow
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

theorem level (r15 r16 r6 r17 r28 r7 r12 : Word)
    (h73 : ((r15 - r16) == 0#64) = true) :
    Flow 70 83 12 (at70 r15 r16 r6 r17 r28 r7 r12)
      (at83 r15 (r6 <<< (3 : Nat)) (r17 <<< (3 : Nat)) r28 r7 r12) := by
  refine ⟨[70, 71, 72, 73],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e16,e6,e17,e28,e7,e12⟩ := hs
  let s70 := s.write (.Regidx 6) ((s.read (.Regidx 6)) <<< (3 : Nat))
  let s71 := s70.write (.Regidx 17) ((s.read (.Regidx 17)) <<< (3 : Nat))
  let s72 := s71.write (.Regidx 5) ((s.read (.Regidx 15)) - (s.read (.Regidx 16)))
  have branch73 : (((s.read (.Regidx 15)) - (s.read (.Regidx 16))) == 0#64) = true := by rw [e15, e16]; exact h73
  have step73 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 73) s72 = some (.offset 332, s72) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 15)) - (s.read (.Regidx 16))) == 0#64) then 332 else 296), s72) = _
    rw [branch73]
    rfl
  refine ⟨s72,?_,?_⟩
  · refine Walk.step (j := 71) (t := s70) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 72) (t := s71) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 73) (t := s72) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 83) (t := s72) (by decide) (by decide) step73 ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      ((s.read (.Regidx 6)) <<< (3 : Nat)) = (r6 <<< (3 : Nat)) ∧
      ((s.read (.Regidx 17)) <<< (3 : Nat)) = (r17 <<< (3 : Nat)) ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e6, e17, e28, e7, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem near (r15 r16 r6 r17 r28 r7 r12 : Word)
    (h73 : ((r15 - r16) == 0#64) = false)
    (h75 : (zopz0zKzJ_u (r15 - r16) 64#64) = false) :
    Flow 70 83 12 (at70 r15 r16 r6 r17 r28 r7 r12)
      (at83 r15 (r6 <<< (3 : Nat)) ((Sail.shift_bits_right (r17 <<< (3 : Nat)) (Sail.BitVec.extractLsb (r15 - r16) 5 0)) ||| (nonzeroBit (Sail.shift_bits_left (r17 <<< (3 : Nat)) (Sail.BitVec.extractLsb (64#64 - (r15 - r16)) 5 0)))) r28 r7 r12) := by
  refine ⟨[70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e16,e6,e17,e28,e7,e12⟩ := hs
  let s70 := s.write (.Regidx 6) ((s.read (.Regidx 6)) <<< (3 : Nat))
  let s71 := s70.write (.Regidx 17) ((s.read (.Regidx 17)) <<< (3 : Nat))
  let s72 := s71.write (.Regidx 5) ((s.read (.Regidx 15)) - (s.read (.Regidx 16)))
  have branch73 : (((s.read (.Regidx 15)) - (s.read (.Regidx 16))) == 0#64) = false := by rw [e15, e16]; exact h73
  have step73 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 73) s72 = some (.offset 296, s72) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 15)) - (s.read (.Regidx 16))) == 0#64) then 332 else 296), s72) = _
    rw [branch73]
    rfl
  let s74 := s72.write (.Regidx 29) 64#64
  have branch75 : (zopz0zKzJ_u ((s.read (.Regidx 15)) - (s.read (.Regidx 16))) 64#64) = false := by rw [e15, e16]; exact h75
  have step75 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 75) s74 = some (.offset 304, s74) := by
    change some (StepTarget.offset (if (zopz0zKzJ_u ((s.read (.Regidx 15)) - (s.read (.Regidx 16))) 64#64) then 328 else 304), s74) = _
    rw [branch75]
    rfl
  let s76 := s74.write (.Regidx 29) (64#64 - ((s.read (.Regidx 15)) - (s.read (.Regidx 16))))
  let s77 := s76.write (.Regidx 29) (Sail.shift_bits_left ((s.read (.Regidx 17)) <<< (3 : Nat)) (Sail.BitVec.extractLsb (64#64 - ((s.read (.Regidx 15)) - (s.read (.Regidx 16)))) 5 0))
  let s78 := s77.write (.Regidx 29) (nonzeroBit (Sail.shift_bits_left ((s.read (.Regidx 17)) <<< (3 : Nat)) (Sail.BitVec.extractLsb (64#64 - ((s.read (.Regidx 15)) - (s.read (.Regidx 16)))) 5 0)))
  let s79 := s78.write (.Regidx 17) (Sail.shift_bits_right ((s.read (.Regidx 17)) <<< (3 : Nat)) (Sail.BitVec.extractLsb ((s.read (.Regidx 15)) - (s.read (.Regidx 16))) 5 0))
  let s80 := s79.write (.Regidx 17) ((Sail.shift_bits_right ((s.read (.Regidx 17)) <<< (3 : Nat)) (Sail.BitVec.extractLsb ((s.read (.Regidx 15)) - (s.read (.Regidx 16))) 5 0)) ||| (nonzeroBit (Sail.shift_bits_left ((s.read (.Regidx 17)) <<< (3 : Nat)) (Sail.BitVec.extractLsb (64#64 - ((s.read (.Regidx 15)) - (s.read (.Regidx 16)))) 5 0))))
  refine ⟨s80,?_,?_⟩
  · refine Walk.step (j := 71) (t := s70) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 72) (t := s71) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 73) (t := s72) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 74) (t := s72) (by decide) (by decide) step73 ?_
    refine Walk.step (j := 75) (t := s74) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 76) (t := s74) (by decide) (by decide) step75 ?_
    refine Walk.step (j := 77) (t := s76) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 78) (t := s77) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 79) (t := s78) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 80) (t := s79) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 81) (t := s80) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 83) (t := s80) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      ((s.read (.Regidx 6)) <<< (3 : Nat)) = (r6 <<< (3 : Nat)) ∧
      ((Sail.shift_bits_right ((s.read (.Regidx 17)) <<< (3 : Nat)) (Sail.BitVec.extractLsb ((s.read (.Regidx 15)) - (s.read (.Regidx 16))) 5 0)) ||| (nonzeroBit (Sail.shift_bits_left ((s.read (.Regidx 17)) <<< (3 : Nat)) (Sail.BitVec.extractLsb (64#64 - ((s.read (.Regidx 15)) - (s.read (.Regidx 16)))) 5 0)))) = ((Sail.shift_bits_right (r17 <<< (3 : Nat)) (Sail.BitVec.extractLsb (r15 - r16) 5 0)) ||| (nonzeroBit (Sail.shift_bits_left (r17 <<< (3 : Nat)) (Sail.BitVec.extractLsb (64#64 - (r15 - r16)) 5 0)))) ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e16, e6, e17, e28, e7, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem far (r15 r16 r6 r17 r28 r7 r12 : Word)
    (h73 : ((r15 - r16) == 0#64) = false)
    (h75 : (zopz0zKzJ_u (r15 - r16) 64#64) = true) :
    Flow 70 83 12 (at70 r15 r16 r6 r17 r28 r7 r12)
      (at83 r15 (r6 <<< (3 : Nat)) (nonzeroBit (r17 <<< (3 : Nat))) r28 r7 r12) := by
  refine ⟨[70, 71, 72, 73, 74, 75, 82],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e16,e6,e17,e28,e7,e12⟩ := hs
  let s70 := s.write (.Regidx 6) ((s.read (.Regidx 6)) <<< (3 : Nat))
  let s71 := s70.write (.Regidx 17) ((s.read (.Regidx 17)) <<< (3 : Nat))
  let s72 := s71.write (.Regidx 5) ((s.read (.Regidx 15)) - (s.read (.Regidx 16)))
  have branch73 : (((s.read (.Regidx 15)) - (s.read (.Regidx 16))) == 0#64) = false := by rw [e15, e16]; exact h73
  have step73 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 73) s72 = some (.offset 296, s72) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 15)) - (s.read (.Regidx 16))) == 0#64) then 332 else 296), s72) = _
    rw [branch73]
    rfl
  let s74 := s72.write (.Regidx 29) 64#64
  have branch75 : (zopz0zKzJ_u ((s.read (.Regidx 15)) - (s.read (.Regidx 16))) 64#64) = true := by rw [e15, e16]; exact h75
  have step75 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 75) s74 = some (.offset 328, s74) := by
    change some (StepTarget.offset (if (zopz0zKzJ_u ((s.read (.Regidx 15)) - (s.read (.Regidx 16))) 64#64) then 328 else 304), s74) = _
    rw [branch75]
    rfl
  let s82 := s74.write (.Regidx 17) (nonzeroBit ((s.read (.Regidx 17)) <<< (3 : Nat)))
  refine ⟨s82,?_,?_⟩
  · refine Walk.step (j := 71) (t := s70) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 72) (t := s71) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 73) (t := s72) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 74) (t := s72) (by decide) (by decide) step73 ?_
    refine Walk.step (j := 75) (t := s74) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 82) (t := s74) (by decide) (by decide) step75 ?_
    refine Walk.step (j := 83) (t := s82) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      ((s.read (.Regidx 6)) <<< (3 : Nat)) = (r6 <<< (3 : Nat)) ∧
      (nonzeroBit ((s.read (.Regidx 17)) <<< (3 : Nat))) = (nonzeroBit (r17 <<< (3 : Nat))) ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e6, e17, e28, e7, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Libp2p.ScoreMeshLeave.RISCV64.Sum
