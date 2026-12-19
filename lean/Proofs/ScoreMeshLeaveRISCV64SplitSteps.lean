import Proofs.ScoreMeshLeaveRISCV64Flow
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

theorem ordered (r13 r14 : Word)
    (h43 : (zopz0zKzJ_u (r13 <<< (1 : Nat)) (r14 <<< (1 : Nat))) = true) :
    Flow 40 47 7 (at40 r13 r14)
      (at47 r13 r14 0#64) := by
  refine ⟨[40, 41, 42, 43],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e14⟩ := hs
  let s40 := s.write (.Regidx 12) 0#64
  let s41 := s40.write (.Regidx 5) ((s.read (.Regidx 13)) <<< (1 : Nat))
  let s42 := s41.write (.Regidx 6) ((s.read (.Regidx 14)) <<< (1 : Nat))
  have branch43 : (zopz0zKzJ_u ((s.read (.Regidx 13)) <<< (1 : Nat)) ((s.read (.Regidx 14)) <<< (1 : Nat))) = true := by rw [e13, e14]; exact h43
  have step43 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 43) s42 = some (.offset 188, s42) := by
    change some (StepTarget.offset (if (zopz0zKzJ_u ((s.read (.Regidx 13)) <<< (1 : Nat)) ((s.read (.Regidx 14)) <<< (1 : Nat))) then 188 else 176), s42) = _
    rw [branch43]
    rfl
  refine ⟨s42,?_,?_⟩
  · refine Walk.step (j := 41) (t := s40) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 42) (t := s41) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 43) (t := s42) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 47) (t := s42) (by decide) (by decide) step43 ?_
    exact Walk.done
  · change (s.read (.Regidx 13)) = r13 ∧
      (s.read (.Regidx 14)) = r14 ∧
      0#64 = 0#64
    rw [ e13, e14]
    exact ⟨rfl,rfl,rfl⟩

theorem swap (r13 r14 : Word)
    (h43 : (zopz0zKzJ_u (r13 <<< (1 : Nat)) (r14 <<< (1 : Nat))) = false) :
    Flow 40 47 7 (at40 r13 r14)
      (at47 r14 r13 0#64) := by
  refine ⟨[40, 41, 42, 43, 44, 45, 46],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e14⟩ := hs
  let s40 := s.write (.Regidx 12) 0#64
  let s41 := s40.write (.Regidx 5) ((s.read (.Regidx 13)) <<< (1 : Nat))
  let s42 := s41.write (.Regidx 6) ((s.read (.Regidx 14)) <<< (1 : Nat))
  have branch43 : (zopz0zKzJ_u ((s.read (.Regidx 13)) <<< (1 : Nat)) ((s.read (.Regidx 14)) <<< (1 : Nat))) = false := by rw [e13, e14]; exact h43
  have step43 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 43) s42 = some (.offset 176, s42) := by
    change some (StepTarget.offset (if (zopz0zKzJ_u ((s.read (.Regidx 13)) <<< (1 : Nat)) ((s.read (.Regidx 14)) <<< (1 : Nat))) then 188 else 176), s42) = _
    rw [branch43]
    rfl
  let s44 := s42.write (.Regidx 5) ((s.read (.Regidx 13)) + 0#64)
  let s45 := s44.write (.Regidx 13) ((s.read (.Regidx 14)) + 0#64)
  let s46 := s45.write (.Regidx 14) (((s.read (.Regidx 13)) + 0#64) + 0#64)
  refine ⟨s46,?_,?_⟩
  · refine Walk.step (j := 41) (t := s40) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 42) (t := s41) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 43) (t := s42) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 44) (t := s42) (by decide) (by decide) step43 ?_
    refine Walk.step (j := 45) (t := s44) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 46) (t := s45) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 47) (t := s46) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change ((s.read (.Regidx 14)) + 0#64) = r14 ∧
      (((s.read (.Regidx 13)) + 0#64) + 0#64) = r13 ∧
      0#64 = 0#64
    repeat rw [BitVec.add_zero]
    rw [ e13, e14]
    exact ⟨rfl,rfl,rfl⟩

theorem unpack (r13 r14 r12 : Word) :
    Flow 47 59 12 (at47 r13 r14 r12)
      (at59 r13 ((r13 <<< (1 : Nat)) >>> (53 : Nat)) ((r14 <<< (1 : Nat)) >>> (53 : Nat)) ((r13 <<< (12 : Nat)) >>> (12 : Nat)) ((r14 <<< (12 : Nat)) >>> (12 : Nat)) (r13 >>> (63 : Nat)) ((r13 ^^^ r14) >>> (63 : Nat)) 2047#64 r12) := by
  refine ⟨[47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e14,e12⟩ := hs
  let s47 := s.write (.Regidx 28) ((s.read (.Regidx 13)) >>> (63 : Nat))
  let s48 := s47.write (.Regidx 7) ((s.read (.Regidx 13)) ^^^ (s.read (.Regidx 14)))
  let s49 := s48.write (.Regidx 7) (((s.read (.Regidx 13)) ^^^ (s.read (.Regidx 14))) >>> (63 : Nat))
  let s50 := s49.write (.Regidx 15) ((s.read (.Regidx 13)) <<< (1 : Nat))
  let s51 := s50.write (.Regidx 15) (((s.read (.Regidx 13)) <<< (1 : Nat)) >>> (53 : Nat))
  let s52 := s51.write (.Regidx 16) ((s.read (.Regidx 14)) <<< (1 : Nat))
  let s53 := s52.write (.Regidx 16) (((s.read (.Regidx 14)) <<< (1 : Nat)) >>> (53 : Nat))
  let s54 := s53.write (.Regidx 6) ((s.read (.Regidx 13)) <<< (12 : Nat))
  let s55 := s54.write (.Regidx 6) (((s.read (.Regidx 13)) <<< (12 : Nat)) >>> (12 : Nat))
  let s56 := s55.write (.Regidx 17) ((s.read (.Regidx 14)) <<< (12 : Nat))
  let s57 := s56.write (.Regidx 17) (((s.read (.Regidx 14)) <<< (12 : Nat)) >>> (12 : Nat))
  let s58 := s57.write (.Regidx 5) 2047#64
  refine ⟨s58,?_,?_⟩
  · refine Walk.step (j := 48) (t := s47) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 49) (t := s48) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 50) (t := s49) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 51) (t := s50) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 52) (t := s51) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 53) (t := s52) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 54) (t := s53) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 55) (t := s54) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 56) (t := s55) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 57) (t := s56) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 58) (t := s57) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 59) (t := s58) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 13)) = r13 ∧
      (((s.read (.Regidx 13)) <<< (1 : Nat)) >>> (53 : Nat)) = ((r13 <<< (1 : Nat)) >>> (53 : Nat)) ∧
      (((s.read (.Regidx 14)) <<< (1 : Nat)) >>> (53 : Nat)) = ((r14 <<< (1 : Nat)) >>> (53 : Nat)) ∧
      (((s.read (.Regidx 13)) <<< (12 : Nat)) >>> (12 : Nat)) = ((r13 <<< (12 : Nat)) >>> (12 : Nat)) ∧
      (((s.read (.Regidx 14)) <<< (12 : Nat)) >>> (12 : Nat)) = ((r14 <<< (12 : Nat)) >>> (12 : Nat)) ∧
      ((s.read (.Regidx 13)) >>> (63 : Nat)) = (r13 >>> (63 : Nat)) ∧
      (((s.read (.Regidx 13)) ^^^ (s.read (.Regidx 14))) >>> (63 : Nat)) = ((r13 ^^^ r14) >>> (63 : Nat)) ∧
      2047#64 = 2047#64 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e13, e14, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ordinary (r13 r15 r16 r6 r17 r28 r7 r5 r12 : Word)
    (h59 : (r15 == r5) = false) :
    Flow 59 62 3 (at59 r13 r15 r16 r6 r17 r28 r7 r5 r12)
      (at62 r15 r16 r6 r17 r28 r7 (1#64 <<< (52 : Nat)) r12) := by
  refine ⟨[59, 60, 61],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e15,e16,e6,e17,e28,e7,e5,e12⟩ := hs
  have branch59 : ((s.read (.Regidx 15)) == (s.read (.Regidx 5))) = false := by rw [e15, e5]; exact h59
  have step59 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 59) s = some (.offset 240, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 15)) == (s.read (.Regidx 5))) then 484 else 240), s) = _
    rw [branch59]
    rfl
  let s60 := s.write (.Regidx 5) 1#64
  let s61 := s60.write (.Regidx 5) (1#64 <<< (52 : Nat))
  refine ⟨s61,?_,?_⟩
  · refine Walk.step (j := 60) (t := s) (by decide) (by decide) step59 ?_
    refine Walk.step (j := 61) (t := s60) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 62) (t := s61) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change (s.read (.Regidx 15)) = r15 ∧
      (s.read (.Regidx 16)) = r16 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 17)) = r17 ∧
      (s.read (.Regidx 28)) = r28 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (1#64 <<< (52 : Nat)) = (1#64 <<< (52 : Nat)) ∧
      (s.read (.Regidx 12)) = r12
    rw [ e15, e16, e6, e17, e28, e7, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exceptional (r13 r15 r16 r6 r17 r28 r7 r5 r12 : Word)
    (h59 : (r15 == r5) = true) :
    Flow 59 121 1 (at59 r13 r15 r16 r6 r17 r28 r7 r5 r12)
      (at121 r13 r16 r6 r17 r7 r5 r12) := by
  refine ⟨[59],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e15,e16,e6,e17,e28,e7,e5,e12⟩ := hs
  have branch59 : ((s.read (.Regidx 15)) == (s.read (.Regidx 5))) = true := by rw [e15, e5]; exact h59
  have step59 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 59) s = some (.offset 484, s) := by
    change some (StepTarget.offset (if ((s.read (.Regidx 15)) == (s.read (.Regidx 5))) then 484 else 240), s) = _
    rw [branch59]
    rfl
  refine ⟨s,?_,?_⟩
  · refine Walk.step (j := 121) (t := s) (by decide) (by decide) step59 ?_
    exact Walk.done
  · change (s.read (.Regidx 13)) = r13 ∧
      (s.read (.Regidx 16)) = r16 ∧
      (s.read (.Regidx 6)) = r6 ∧
      (s.read (.Regidx 17)) = r17 ∧
      (s.read (.Regidx 7)) = r7 ∧
      (s.read (.Regidx 5)) = r5 ∧
      (s.read (.Regidx 12)) = r12
    rw [ e13, e16, e6, e17, e7, e5, e12]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Libp2p.ScoreMeshLeave.RISCV64.Sum
