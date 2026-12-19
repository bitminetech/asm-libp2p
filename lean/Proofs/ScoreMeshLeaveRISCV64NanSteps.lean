import Proofs.ScoreMeshLeaveRISCV64Flow
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

theorem infSingle (r13 r16 r6 r17 r7 r5 r12 : Word)
    (h121 : (r6 != 0#64) = false)
    (h122 : (r16 != r5) = true) :
    Flow 121 137 3 (at121 r13 r16 r6 r17 r7 r5 r12)
      (at137 r13 r12) := by
  refine ⟨[121, 122],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e16,e6,e17,e7,e5,e12⟩ := hs
  have branch121 : ((s.read (.Regidx 6)) != 0#64) = false := by rw [e6]; exact h121
  have step121 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 121) s = some (.offset 488, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 6)) != 0#64) then 504 else 488), s) = _
    rw [branch121]
    rfl
  have branch122 : ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) = true := by rw [e16, e5]; exact h122
  have step122 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 122) s = some (.offset 548, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) then 548 else 492), s) = _
    rw [branch122]
    rfl
  refine ⟨s,?_,?_⟩
  · refine Walk.step (j := 122) (t := s) (by decide) (by decide) step121 ?_
    refine Walk.step (j := 137) (t := s) (by decide) (by decide) step122 ?_
    exact Walk.done
  · change (s.read (.Regidx 13)) = r13 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e13, e12]
    exact ⟨rfl,rfl⟩

theorem infPair (r13 r16 r6 r17 r7 r5 r12 : Word)
    (h121 : (r6 != 0#64) = false)
    (h122 : (r16 != r5) = false)
    (h123 : (r7 == 0#64) = true) :
    Flow 121 137 3 (at121 r13 r16 r6 r17 r7 r5 r12)
      (at137 r13 r12) := by
  refine ⟨[121, 122, 123],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e16,e6,e17,e7,e5,e12⟩ := hs
  have branch121 : ((s.read (.Regidx 6)) != 0#64) = false := by rw [e6]; exact h121
  have step121 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 121) s = some (.offset 488, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 6)) != 0#64) then 504 else 488), s) = _
    rw [branch121]
    rfl
  have branch122 : ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) = false := by rw [e16, e5]; exact h122
  have step122 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 122) s = some (.offset 492, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) then 548 else 492), s) = _
    rw [branch122]
    rfl
  have branch123 : ((s.read (.Regidx 7)) == 0#64) = true := by rw [e7]; exact h123
  have step123 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 123) s = some (.offset 548, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 7)) == 0#64) then 548 else 496), s) = _
    rw [branch123]
    rfl
  refine ⟨s,?_,?_⟩
  · refine Walk.step (j := 122) (t := s) (by decide) (by decide) step121 ?_
    refine Walk.step (j := 123) (t := s) (by decide) (by decide) step122 ?_
    refine Walk.step (j := 137) (t := s) (by decide) (by decide) step123 ?_
    exact Walk.done
  · change (s.read (.Regidx 13)) = r13 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e13, e12]
    exact ⟨rfl,rfl⟩

theorem infCancel (r13 r16 r6 r17 r7 r5 r12 : Word)
    (h121 : (r6 != 0#64) = false)
    (h122 : (r16 != r5) = false)
    (h123 : (r7 == 0#64) = false) :
    Flow 121 133 5 (at121 r13 r16 r6 r17 r7 r5 r12)
      (at133 16#64) := by
  refine ⟨[121, 122, 123, 124, 125],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e16,e6,e17,e7,e5,e12⟩ := hs
  have branch121 : ((s.read (.Regidx 6)) != 0#64) = false := by rw [e6]; exact h121
  have step121 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 121) s = some (.offset 488, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 6)) != 0#64) then 504 else 488), s) = _
    rw [branch121]
    rfl
  have branch122 : ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) = false := by rw [e16, e5]; exact h122
  have step122 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 122) s = some (.offset 492, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) then 548 else 492), s) = _
    rw [branch122]
    rfl
  have branch123 : ((s.read (.Regidx 7)) == 0#64) = false := by rw [e7]; exact h123
  have step123 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 123) s = some (.offset 496, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 7)) == 0#64) then 548 else 496), s) = _
    rw [branch123]
    rfl
  let s124 := s.write (.Regidx 12) 16#64
  refine ⟨s124,?_,?_⟩
  · refine Walk.step (j := 122) (t := s) (by decide) (by decide) step121 ?_
    refine Walk.step (j := 123) (t := s) (by decide) (by decide) step122 ?_
    refine Walk.step (j := 124) (t := s) (by decide) (by decide) step123 ?_
    refine Walk.step (j := 125) (t := s124) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 133) (t := s124) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change 16#64 = 16#64
    exact rfl

theorem nanHi (r13 r16 r6 r17 r7 r5 r12 : Word)
    (h121 : (r6 != 0#64) = true) :
    Flow 121 126 1 (at121 r13 r16 r6 r17 r7 r5 r12)
      (at126 r16 r6 r17 r5 r12) := by
  refine ⟨[121],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e16,e6,e17,e7,e5,e12⟩ := hs
  have branch121 : ((s.read (.Regidx 6)) != 0#64) = true := by rw [e6]; exact h121
  have step121 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 121) s = some (.offset 504, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 6)) != 0#64) then 504 else 488), s) = _
    rw [branch121]
    rfl
  refine ⟨s,?_,?_⟩
  · refine Walk.step (j := 126) (t := s) (by decide) (by decide) step121 ?_
    exact Walk.done
  · change (s.read (.Regidx 16)) = r16 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 17)) = r17 ∧
      (s.read (.Regidx 5)) = r5 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e16, e6, e17, e5, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem signalHi (r16 r6 r17 r5 r12 : Word)
    (h127 : ((r6 >>> (51 : Nat)) == 0#64) = true) :
    Flow 126 133 7 (at126 r16 r6 r17 r5 r12)
      (at133 16#64) := by
  refine ⟨[126, 127, 132],by decide,fun s hs => ?_⟩
  obtain ⟨e16,e6,e17,e5,e12⟩ := hs
  let s126 := s.write (.Regidx 29) ((s.read (.Regidx 6)) >>> (51 : Nat))
  have branch127 : (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) = true := by rw [e6]; exact h127
  have step127 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 127) s126 = some (.offset 528, s126) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) then 528 else 512), s126) = _
    rw [branch127]
    rfl
  let s132 := s126.write (.Regidx 12) 16#64
  refine ⟨s132,?_,?_⟩
  · refine Walk.step (j := 127) (t := s126) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 132) (t := s126) (by decide) (by decide) step127 ?_
    refine Walk.step (j := 133) (t := s132) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change 16#64 = 16#64
    exact rfl

theorem quietSingle (r16 r6 r17 r5 r12 : Word)
    (h127 : ((r6 >>> (51 : Nat)) == 0#64) = false)
    (h128 : (r16 != r5) = true) :
    Flow 126 133 7 (at126 r16 r6 r17 r5 r12)
      (at133 r12) := by
  refine ⟨[126, 127, 128],by decide,fun s hs => ?_⟩
  obtain ⟨e16,e6,e17,e5,e12⟩ := hs
  let s126 := s.write (.Regidx 29) ((s.read (.Regidx 6)) >>> (51 : Nat))
  have branch127 : (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) = false := by rw [e6]; exact h127
  have step127 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 127) s126 = some (.offset 512, s126) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) then 528 else 512), s126) = _
    rw [branch127]
    rfl
  have branch128 : ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) = true := by rw [e16, e5]; exact h128
  have step128 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 128) s126 = some (.offset 532, s126) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) then 532 else 516), s126) = _
    rw [branch128]
    rfl
  refine ⟨s126,?_,?_⟩
  · refine Walk.step (j := 127) (t := s126) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 128) (t := s126) (by decide) (by decide) step127 ?_
    refine Walk.step (j := 133) (t := s126) (by decide) (by decide) step128 ?_
    exact Walk.done
  · change (s.read (.Regidx 12)) = r12
    rw [ e12]

theorem quietInf (r16 r6 r17 r5 r12 : Word)
    (h127 : ((r6 >>> (51 : Nat)) == 0#64) = false)
    (h128 : (r16 != r5) = false)
    (h129 : (r17 == 0#64) = true) :
    Flow 126 133 7 (at126 r16 r6 r17 r5 r12)
      (at133 r12) := by
  refine ⟨[126, 127, 128, 129],by decide,fun s hs => ?_⟩
  obtain ⟨e16,e6,e17,e5,e12⟩ := hs
  let s126 := s.write (.Regidx 29) ((s.read (.Regidx 6)) >>> (51 : Nat))
  have branch127 : (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) = false := by rw [e6]; exact h127
  have step127 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 127) s126 = some (.offset 512, s126) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) then 528 else 512), s126) = _
    rw [branch127]
    rfl
  have branch128 : ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) = false := by rw [e16, e5]; exact h128
  have step128 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 128) s126 = some (.offset 516, s126) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) then 532 else 516), s126) = _
    rw [branch128]
    rfl
  have branch129 : ((s.read (.Regidx 17)) == 0#64) = true := by rw [e17]; exact h129
  have step129 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 129) s126 = some (.offset 532, s126) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 17)) == 0#64) then 532 else 520), s126) = _
    rw [branch129]
    rfl
  refine ⟨s126,?_,?_⟩
  · refine Walk.step (j := 127) (t := s126) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 128) (t := s126) (by decide) (by decide) step127 ?_
    refine Walk.step (j := 129) (t := s126) (by decide) (by decide) step128 ?_
    refine Walk.step (j := 133) (t := s126) (by decide) (by decide) step129 ?_
    exact Walk.done
  · change (s.read (.Regidx 12)) = r12
    rw [ e12]

theorem quietPair (r16 r6 r17 r5 r12 : Word)
    (h127 : ((r6 >>> (51 : Nat)) == 0#64) = false)
    (h128 : (r16 != r5) = false)
    (h129 : (r17 == 0#64) = false)
    (h131 : ((r17 >>> (51 : Nat)) != 0#64) = true) :
    Flow 126 133 7 (at126 r16 r6 r17 r5 r12)
      (at133 r12) := by
  refine ⟨[126, 127, 128, 129, 130, 131],by decide,fun s hs => ?_⟩
  obtain ⟨e16,e6,e17,e5,e12⟩ := hs
  let s126 := s.write (.Regidx 29) ((s.read (.Regidx 6)) >>> (51 : Nat))
  have branch127 : (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) = false := by rw [e6]; exact h127
  have step127 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 127) s126 = some (.offset 512, s126) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) then 528 else 512), s126) = _
    rw [branch127]
    rfl
  have branch128 : ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) = false := by rw [e16, e5]; exact h128
  have step128 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 128) s126 = some (.offset 516, s126) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) then 532 else 516), s126) = _
    rw [branch128]
    rfl
  have branch129 : ((s.read (.Regidx 17)) == 0#64) = false := by rw [e17]; exact h129
  have step129 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 129) s126 = some (.offset 520, s126) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 17)) == 0#64) then 532 else 520), s126) = _
    rw [branch129]
    rfl
  let s130 := s126.write (.Regidx 29) ((s.read (.Regidx 17)) >>> (51 : Nat))
  have branch131 : (((s.read (.Regidx 17)) >>> (51 : Nat)) != 0#64) = true := by rw [e17]; exact h131
  have step131 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 131) s130 = some (.offset 532, s130) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 17)) >>> (51 : Nat)) != 0#64) then 532 else 528), s130) = _
    rw [branch131]
    rfl
  refine ⟨s130,?_,?_⟩
  · refine Walk.step (j := 127) (t := s126) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 128) (t := s126) (by decide) (by decide) step127 ?_
    refine Walk.step (j := 129) (t := s126) (by decide) (by decide) step128 ?_
    refine Walk.step (j := 130) (t := s126) (by decide) (by decide) step129 ?_
    refine Walk.step (j := 131) (t := s130) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 133) (t := s130) (by decide) (by decide) step131 ?_
    exact Walk.done
  · change (s.read (.Regidx 12)) = r12
    rw [ e12]

theorem signalLo (r16 r6 r17 r5 r12 : Word)
    (h127 : ((r6 >>> (51 : Nat)) == 0#64) = false)
    (h128 : (r16 != r5) = false)
    (h129 : (r17 == 0#64) = false)
    (h131 : ((r17 >>> (51 : Nat)) != 0#64) = false) :
    Flow 126 133 7 (at126 r16 r6 r17 r5 r12)
      (at133 16#64) := by
  refine ⟨[126, 127, 128, 129, 130, 131, 132],by decide,fun s hs => ?_⟩
  obtain ⟨e16,e6,e17,e5,e12⟩ := hs
  let s126 := s.write (.Regidx 29) ((s.read (.Regidx 6)) >>> (51 : Nat))
  have branch127 : (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) = false := by rw [e6]; exact h127
  have step127 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 127) s126 = some (.offset 512, s126) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 6)) >>> (51 : Nat)) == 0#64) then 528 else 512), s126) = _
    rw [branch127]
    rfl
  have branch128 : ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) = false := by rw [e16, e5]; exact h128
  have step128 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 128) s126 = some (.offset 516, s126) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 16)) != (s.read (.Regidx 5))) then 532 else 516), s126) = _
    rw [branch128]
    rfl
  have branch129 : ((s.read (.Regidx 17)) == 0#64) = false := by rw [e17]; exact h129
  have step129 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 129) s126 = some (.offset 520, s126) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 17)) == 0#64) then 532 else 520), s126) = _
    rw [branch129]
    rfl
  let s130 := s126.write (.Regidx 29) ((s.read (.Regidx 17)) >>> (51 : Nat))
  have branch131 : (((s.read (.Regidx 17)) >>> (51 : Nat)) != 0#64) = false := by rw [e17]; exact h131
  have step131 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 131) s130 = some (.offset 528, s130) := by
    change some (StepTarget.offset (if (((s.read (.Regidx 17)) >>> (51 : Nat)) != 0#64) then 532 else 528), s130) = _
    rw [branch131]
    rfl
  let s132 := s130.write (.Regidx 12) 16#64
  refine ⟨s132,?_,?_⟩
  · refine Walk.step (j := 127) (t := s126) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 128) (t := s126) (by decide) (by decide) step127 ?_
    refine Walk.step (j := 129) (t := s126) (by decide) (by decide) step128 ?_
    refine Walk.step (j := 130) (t := s126) (by decide) (by decide) step129 ?_
    refine Walk.step (j := 131) (t := s130) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 132) (t := s130) (by decide) (by decide) step131 ?_
    refine Walk.step (j := 133) (t := s132) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change 16#64 = 16#64
    exact rfl

theorem nanBits (r12 : Word) :
    Flow 133 137 4 (at133 r12)
      (at137 (((2047#64 <<< (1 : Nat)) ||| 1#64) <<< (51 : Nat)) r12) := by
  refine ⟨[133, 134, 135, 136],by decide,fun s hs => ?_⟩
  have e12 := hs
  let s133 := s.write (.Regidx 13) 2047#64
  let s134 := s133.write (.Regidx 13) (2047#64 <<< (1 : Nat))
  let s135 := s134.write (.Regidx 13) ((2047#64 <<< (1 : Nat)) ||| 1#64)
  let s136 := s135.write (.Regidx 13) (((2047#64 <<< (1 : Nat)) ||| 1#64) <<< (51 : Nat))
  refine ⟨s136,?_,?_⟩
  · refine Walk.step (j := 134) (t := s133) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 135) (t := s134) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 136) (t := s135) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 137) (t := s136) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (((2047#64 <<< (1 : Nat)) ||| 1#64) <<< (51 : Nat)) = (((2047#64 <<< (1 : Nat)) ||| 1#64) <<< (51 : Nat)) ∧
      (s.read (.Regidx 12)) = r12
    rw [ e12]
    exact ⟨rfl,rfl⟩

end Libp2p.ScoreMeshLeave.RISCV64.Sum
