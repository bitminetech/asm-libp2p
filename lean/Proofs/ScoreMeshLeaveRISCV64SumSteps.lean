import Proofs.ScoreMeshLeaveRISCV64Flow
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

theorem plus (r15 r6 r17 r28 r7 r12 : Word)
    (h83 : (r7 != 0#64) = false) :
    Flow 83 85 2 (at83 r15 r6 r17 r28 r7 r12)
      (at85 r15 (r6 + r17) r28) := by
  refine ⟨[83, 84],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e17,e28,e7,e12⟩ := hs
  have branch83 : ((s.read (.Regidx 7)) != 0#64) = false := by rw [e7]; exact h83
  have step83 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 83) s = some (.offset 336, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 7)) != 0#64) then 368 else 336), s) = _
    rw [branch83]
    rfl
  let s84 := s.write (.Regidx 6) ((s.read (.Regidx 6)) + (s.read (.Regidx 17)))
  refine ⟨s84,?_,?_⟩
  · refine Walk.step (j := 84) (t := s) (by decide) (by decide) step83 ?_
    refine Walk.step (j := 85) (t := s84) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      ((s.read (.Regidx 6)) + (s.read (.Regidx 17))) = (r6 + r17) ∧
      (s.read (.Regidx 28)) = r28
    rw [ e15, e6, e17, e28]
    exact ⟨rfl,rfl,rfl⟩

theorem wideSum (r15 r6 r28 : Word)
    (h86 : ((r6 >>> (56 : Nat)) == 0#64) = false) :
    Flow 85 103 7 (at85 r15 r6 r28)
      (at103 (r15 + 1#64) ((r6 >>> (1 : Nat)) ||| (r6 &&& 1#64)) r28) := by
  refine ⟨[85, 86, 87, 88, 89, 90, 91],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28⟩ := hs
  let s85 := s.write (.Regidx 5) ((s.read (.Regidx 6)) >>> (56 : Nat))
  have branch86 : (((s.read (.Regidx 6)) >>> (56 : Nat)) == 0#64) = false := by rw [e6]; exact h86
  have step86 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 86) s85 = some (.offset 348, s85) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (56 : Nat)) == 0#64) then 412 else 348), s85) = _
    rw [branch86]
    rfl
  let s87 := s85.write (.Regidx 5) ((s.read (.Regidx 6)) &&& 1#64)
  let s88 := s87.write (.Regidx 6) ((s.read (.Regidx 6)) >>> (1 : Nat))
  let s89 := s88.write (.Regidx 6) (((s.read (.Regidx 6)) >>> (1 : Nat)) ||| ((s.read (.Regidx 6)) &&& 1#64))
  let s90 := s89.write (.Regidx 15) ((s.read (.Regidx 15)) + 1#64)
  refine ⟨s90,?_,?_⟩
  · refine Walk.step (j := 86) (t := s85) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 87) (t := s85) (by decide) (by decide) step86 ?_
    refine Walk.step (j := 88) (t := s87) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 89) (t := s88) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 90) (t := s89) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 91) (t := s90) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 103) (t := s90) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change ((s.read (.Regidx 15)) + 1#64) = (r15 + 1#64) ∧
      (((s.read (.Regidx 6)) >>> (1 : Nat)) ||| ((s.read (.Regidx 6)) &&& 1#64)) = ((r6 >>> (1 : Nat)) ||| (r6 &&& 1#64)) ∧
      (s.read (.Regidx 28)) = r28
    rw [ e15, e6, e28]
    exact ⟨rfl,rfl,rfl⟩

theorem shortSum (r15 r6 r28 : Word)
    (h86 : ((r6 >>> (56 : Nat)) == 0#64) = true) :
    Flow 85 103 7 (at85 r15 r6 r28)
      (at103 r15 r6 r28) := by
  refine ⟨[85, 86],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28⟩ := hs
  let s85 := s.write (.Regidx 5) ((s.read (.Regidx 6)) >>> (56 : Nat))
  have branch86 : (((s.read (.Regidx 6)) >>> (56 : Nat)) == 0#64) = true := by rw [e6]; exact h86
  have step86 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 86) s85 = some (.offset 412, s85) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (56 : Nat)) == 0#64) then 412 else 348), s85) = _
    rw [branch86]
    rfl
  refine ⟨s85,?_,?_⟩
  · refine Walk.step (j := 86) (t := s85) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 103) (t := s85) (by decide) (by decide) step86 ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 28)) = r28
    rw [ e15, e6, e28]
    exact ⟨rfl,rfl,rfl⟩

theorem minus (r15 r6 r17 r28 r7 r12 : Word)
    (h83 : (r7 != 0#64) = true) :
    Flow 83 93 2 (at83 r15 r6 r17 r28 r7 r12)
      (at93 r15 (r6 - r17) r28 r12) := by
  refine ⟨[83, 92],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e17,e28,e7,e12⟩ := hs
  have branch83 : ((s.read (.Regidx 7)) != 0#64) = true := by rw [e7]; exact h83
  have step83 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 83) s = some (.offset 368, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 7)) != 0#64) then 368 else 336), s) = _
    rw [branch83]
    rfl
  let s92 := s.write (.Regidx 6) ((s.read (.Regidx 6)) - (s.read (.Regidx 17)))
  refine ⟨s92,?_,?_⟩
  · refine Walk.step (j := 92) (t := s) (by decide) (by decide) step83 ?_
    refine Walk.step (j := 93) (t := s92) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      ((s.read (.Regidx 6)) - (s.read (.Regidx 17))) = (r6 - r17) ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e6, e17, e28, e12]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem cancel (r15 r6 r28 r12 : Word)
    (h93 : (r6 == 0#64) = true) :
    Flow 93 137 3 (at93 r15 r6 r28 r12)
      (at137 0#64 r12) := by
  refine ⟨[93, 101, 102],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28,e12⟩ := hs
  have branch93 : ((s.read (.Regidx 6)) == 0#64) = true := by rw [e6]; exact h93
  have step93 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 93) s = some (.offset 404, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 6)) == 0#64) then 404 else 376), s) = _
    rw [branch93]
    rfl
  let s101 := s.write (.Regidx 13) 0#64
  refine ⟨s101,?_,?_⟩
  · refine Walk.step (j := 101) (t := s) (by decide) (by decide) step93 ?_
    refine Walk.step (j := 102) (t := s101) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 137) (t := s101) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change 0#64 = 0#64 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e12]
    exact ⟨rfl,rfl⟩

theorem different (r15 r6 r28 r12 : Word)
    (h93 : (r6 == 0#64) = false) :
    Flow 93 95 2 (at93 r15 r6 r28 r12)
      (at95 r15 r6 r28 1#64) := by
  refine ⟨[93, 94],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28,e12⟩ := hs
  have branch93 : ((s.read (.Regidx 6)) == 0#64) = false := by rw [e6]; exact h93
  have step93 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 93) s = some (.offset 376, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 6)) == 0#64) then 404 else 376), s) = _
    rw [branch93]
    rfl
  let s94 := s.write (.Regidx 29) 1#64
  refine ⟨s94,?_,?_⟩
  · refine Walk.step (j := 94) (t := s) (by decide) (by decide) step93 ?_
    refine Walk.step (j := 95) (t := s94) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 28)) = r28 ∧
      1#64 = 1#64
    rw [ e15, e6, e28]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem floor (r15 r6 r28 r29 : Word)
    (h95 : (r15 == r29) = true) :
    Flow 95 103 3 (at95 r15 r6 r28 r29)
      (at103 r15 r6 r28) := by
  refine ⟨[95],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28,e29⟩ := hs
  have branch95 : ((s.read (.Regidx 15)) == (s.read (.Regidx 29))) = true := by rw [e15, e29]; exact h95
  have step95 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 95) s = some (.offset 412, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 15)) == (s.read (.Regidx 29))) then 412 else 384), s) = _
    rw [branch95]
    rfl
  refine ⟨s,?_,?_⟩
  · refine Walk.step (j := 103) (t := s) (by decide) (by decide) step95 ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 28)) = r28
    rw [ e15, e6, e28]
    exact ⟨rfl,rfl,rfl⟩

theorem leading (r15 r6 r28 r29 : Word)
    (h95 : (r15 == r29) = false)
    (h97 : ((r6 >>> (55 : Nat)) != 0#64) = true) :
    Flow 95 103 3 (at95 r15 r6 r28 r29)
      (at103 r15 r6 r28) := by
  refine ⟨[95, 96, 97],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28,e29⟩ := hs
  have branch95 : ((s.read (.Regidx 15)) == (s.read (.Regidx 29))) = false := by rw [e15, e29]; exact h95
  have step95 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 95) s = some (.offset 384, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 15)) == (s.read (.Regidx 29))) then 412 else 384), s) = _
    rw [branch95]
    rfl
  let s96 := s.write (.Regidx 5) ((s.read (.Regidx 6)) >>> (55 : Nat))
  have branch97 : (((s.read (.Regidx 6)) >>> (55 : Nat)) != 0#64) = true := by rw [e6]; exact h97
  have step97 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 97) s96 = some (.offset 412, s96) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (55 : Nat)) != 0#64) then 412 else 392), s96) = _
    rw [branch97]
    rfl
  refine ⟨s96,?_,?_⟩
  · refine Walk.step (j := 96) (t := s) (by decide) (by decide) step95 ?_
    refine Walk.step (j := 97) (t := s96) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 103) (t := s96) (by decide) (by decide) step97 ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 28)) = r28
    rw [ e15, e6, e28]
    exact ⟨rfl,rfl,rfl⟩

theorem bump (r15 r6 r28 r29 : Word)
    (h95 : (r15 == r29) = false)
    (h97 : ((r6 >>> (55 : Nat)) != 0#64) = false) :
    Flow 95 95 6 (at95 r15 r6 r28 r29)
      (at95 (r15 + (-1#64)) (r6 <<< (1 : Nat)) r28 r29) := by
  refine ⟨[95, 96, 97, 98, 99, 100],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28,e29⟩ := hs
  have branch95 : ((s.read (.Regidx 15)) == (s.read (.Regidx 29))) = false := by rw [e15, e29]; exact h95
  have step95 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 95) s = some (.offset 384, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 15)) == (s.read (.Regidx 29))) then 412 else 384), s) = _
    rw [branch95]
    rfl
  let s96 := s.write (.Regidx 5) ((s.read (.Regidx 6)) >>> (55 : Nat))
  have branch97 : (((s.read (.Regidx 6)) >>> (55 : Nat)) != 0#64) = false := by rw [e6]; exact h97
  have step97 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 97) s96 = some (.offset 392, s96) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (55 : Nat)) != 0#64) then 412 else 392), s96) = _
    rw [branch97]
    rfl
  let s98 := s96.write (.Regidx 6) ((s.read (.Regidx 6)) <<< (1 : Nat))
  let s99 := s98.write (.Regidx 15) ((s.read (.Regidx 15)) + (-1#64))
  refine ⟨s99,?_,?_⟩
  · refine Walk.step (j := 96) (t := s) (by decide) (by decide) step95 ?_
    refine Walk.step (j := 97) (t := s96) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 98) (t := s96) (by decide) (by decide) step97 ?_
    refine Walk.step (j := 99) (t := s98) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 100) (t := s99) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 95) (t := s99) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change ((s.read (.Regidx 15)) + (-1#64)) = (r15 + (-1#64)) ∧
      ((s.read (.Regidx 6)) <<< (1 : Nat)) = (r6 <<< (1 : Nat)) ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 29)) = r29
    rw [ e15, e6, e28, e29]
    exact ⟨rfl,rfl,rfl,rfl⟩

end Libp2p.ScoreMeshLeave.RISCV64.Sum
