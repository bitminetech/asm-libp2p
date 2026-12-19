import Proofs.ScoreMeshLeaveRISCV64Flow
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

theorem normalHi (r15 r16 r6 r17 r28 r7 r5 r12 : Word)
    (h62 : (r15 == 0#64) = false) :
    Flow 62 66 3 (at62 r15 r16 r6 r17 r28 r7 r5 r12)
      (at66 r15 r16 (r6 ||| r5) r17 r28 r7 r5 r12) := by
  refine ⟨[62, 63, 64],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e16,e6,e17,e28,e7,e5,e12⟩ := hs
  have branch62 : ((s.read (.Regidx 15)) == 0#64) = false := by rw [e15]; exact h62
  have step62 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 62) s = some (.offset 252, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 15)) == 0#64) then 260 else 252), s) = _
    rw [branch62]
    rfl
  let s63 := s.write (.Regidx 6) ((s.read (.Regidx 6)) ||| (s.read (.Regidx 5)))
  refine ⟨s63,?_,?_⟩
  · refine Walk.step (j := 63) (t := s) (by decide) (by decide) step62 ?_
    refine Walk.step (j := 64) (t := s63) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 66) (t := s63) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      (s.read (.Regidx 16)) = r16 ∧
      ((s.read (.Regidx 6)) ||| (s.read (.Regidx 5))) = (r6 ||| r5) ∧
      (s.read (.Regidx 17)) = r17 ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 5)) = r5 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e16, e6, e17, e28, e7, e5, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tinyHi (r15 r16 r6 r17 r28 r7 r5 r12 : Word)
    (h62 : (r15 == 0#64) = true) :
    Flow 62 66 3 (at62 r15 r16 r6 r17 r28 r7 r5 r12)
      (at66 1#64 r16 r6 r17 r28 r7 r5 r12) := by
  refine ⟨[62, 65],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e16,e6,e17,e28,e7,e5,e12⟩ := hs
  have branch62 : ((s.read (.Regidx 15)) == 0#64) = true := by rw [e15]; exact h62
  have step62 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 62) s = some (.offset 260, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 15)) == 0#64) then 260 else 252), s) = _
    rw [branch62]
    rfl
  let s65 := s.write (.Regidx 15) 1#64
  refine ⟨s65,?_,?_⟩
  · refine Walk.step (j := 65) (t := s) (by decide) (by decide) step62 ?_
    refine Walk.step (j := 66) (t := s65) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change 1#64 = 1#64 ∧
      (s.read (.Regidx 16)) = r16 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 17)) = r17 ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 5)) = r5 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e16, e6, e17, e28, e7, e5, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem normalLo (r15 r16 r6 r17 r28 r7 r5 r12 : Word)
    (h66 : (r16 == 0#64) = false) :
    Flow 66 70 3 (at66 r15 r16 r6 r17 r28 r7 r5 r12)
      (at70 r15 r16 r6 (r17 ||| r5) r28 r7 r12) := by
  refine ⟨[66, 67, 68],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e16,e6,e17,e28,e7,e5,e12⟩ := hs
  have branch66 : ((s.read (.Regidx 16)) == 0#64) = false := by rw [e16]; exact h66
  have step66 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 66) s = some (.offset 268, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) == 0#64) then 276 else 268), s) = _
    rw [branch66]
    rfl
  let s67 := s.write (.Regidx 17) ((s.read (.Regidx 17)) ||| (s.read (.Regidx 5)))
  refine ⟨s67,?_,?_⟩
  · refine Walk.step (j := 67) (t := s) (by decide) (by decide) step66 ?_
    refine Walk.step (j := 68) (t := s67) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 70) (t := s67) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      (s.read (.Regidx 16)) = r16 ∧
      (s.read (.Regidx 6)) = r6 ∧
      ((s.read (.Regidx 17)) ||| (s.read (.Regidx 5))) = (r17 ||| r5) ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e16, e6, e17, e28, e7, e5, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tinyLo (r15 r16 r6 r17 r28 r7 r5 r12 : Word)
    (h66 : (r16 == 0#64) = true) :
    Flow 66 70 3 (at66 r15 r16 r6 r17 r28 r7 r5 r12)
      (at70 r15 1#64 r6 r17 r28 r7 r12) := by
  refine ⟨[66, 69],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e16,e6,e17,e28,e7,e5,e12⟩ := hs
  have branch66 : ((s.read (.Regidx 16)) == 0#64) = true := by rw [e16]; exact h66
  have step66 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 66) s = some (.offset 276, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) == 0#64) then 276 else 268), s) = _
    rw [branch66]
    rfl
  let s69 := s.write (.Regidx 16) 1#64
  refine ⟨s69,?_,?_⟩
  · refine Walk.step (j := 69) (t := s) (by decide) (by decide) step66 ?_
    refine Walk.step (j := 70) (t := s69) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      1#64 = 1#64 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 17)) = r17 ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e6, e17, e28, e7, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Libp2p.ScoreMeshLeave.RISCV64.Sum
