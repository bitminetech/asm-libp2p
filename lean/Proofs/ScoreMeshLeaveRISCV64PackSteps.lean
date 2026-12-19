import Proofs.ScoreMeshLeaveRISCV64Flow
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

theorem roundBits (r15 r6 r28 : Word) :
    Flow 103 115 12 (at103 r15 r6 r28)
      (at115 (((r15 + (-1#64)) <<< (52 : Nat)) + (((r6 + 3#64) + ((r6 >>> (3 : Nat)) &&& 1#64)) >>> (3 : Nat))) (nonzeroBit (r6 &&& 7#64)) r28 (2047#64 <<< (52 : Nat))) := by
  refine ⟨[103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114],by decide,fun s hs => ?_⟩
  obtain ⟨e15,e6,e28⟩ := hs
  let s103 := s.write (.Regidx 5) ((s.read (.Regidx 6)) &&& 7#64)
  let s104 := s103.write (.Regidx 12) (nonzeroBit ((s.read (.Regidx 6)) &&& 7#64))
  let s105 := s104.write (.Regidx 5) ((s.read (.Regidx 6)) >>> (3 : Nat))
  let s106 := s105.write (.Regidx 5) (((s.read (.Regidx 6)) >>> (3 : Nat)) &&& 1#64)
  let s107 := s106.write (.Regidx 6) ((s.read (.Regidx 6)) + 3#64)
  let s108 := s107.write (.Regidx 6) (((s.read (.Regidx 6)) + 3#64) + (((s.read (.Regidx 6)) >>> (3 : Nat)) &&& 1#64))
  let s109 := s108.write (.Regidx 6) ((((s.read (.Regidx 6)) + 3#64) + (((s.read (.Regidx 6)) >>> (3 : Nat)) &&& 1#64)) >>> (3 : Nat))
  let s110 := s109.write (.Regidx 15) ((s.read (.Regidx 15)) + (-1#64))
  let s111 := s110.write (.Regidx 15) (((s.read (.Regidx 15)) + (-1#64)) <<< (52 : Nat))
  let s112 := s111.write (.Regidx 13) ((((s.read (.Regidx 15)) + (-1#64)) <<< (52 : Nat)) + ((((s.read (.Regidx 6)) + 3#64) + (((s.read (.Regidx 6)) >>> (3 : Nat)) &&& 1#64)) >>> (3 : Nat)))
  let s113 := s112.write (.Regidx 5) 2047#64
  let s114 := s113.write (.Regidx 5) (2047#64 <<< (52 : Nat))
  refine ⟨s114,?_,?_⟩
  · refine Walk.step (j := 104) (t := s103) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 105) (t := s104) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 106) (t := s105) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 107) (t := s106) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 108) (t := s107) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 109) (t := s108) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 110) (t := s109) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 111) (t := s110) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 112) (t := s111) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 113) (t := s112) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 114) (t := s113) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 115) (t := s114) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change ((((s.read (.Regidx 15)) + (-1#64)) <<< (52 : Nat)) + ((((s.read (.Regidx 6)) + 3#64) + (((s.read (.Regidx 6)) >>> (3 : Nat)) &&& 1#64)) >>> (3 : Nat))) = (((r15 + (-1#64)) <<< (52 : Nat)) + (((r6 + 3#64) + ((r6 >>> (3 : Nat)) &&& 1#64)) >>> (3 : Nat))) ∧
      (nonzeroBit ((s.read (.Regidx 6)) &&& 7#64)) = (nonzeroBit (r6 &&& 7#64)) ∧
      (s.read (.Regidx 28)) = r28 ∧
      (2047#64 <<< (52 : Nat)) = (2047#64 <<< (52 : Nat))
    rw [ e15, e6, e28]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem fits (r13 r12 r28 r5 : Word)
    (h115 : (zopz0zI_u r13 r5) = true) :
    Flow 115 118 3 (at115 r13 r12 r28 r5)
      (at118 r13 r12 r28) := by
  refine ⟨[115],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e12,e28,e5⟩ := hs
  have branch115 : (zopz0zI_u (s.read (.Regidx 13)) (s.read (.Regidx 5))) = true := by rw [e13, e5]; exact h115
  have step115 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 115) s = some (.offset 472, s) := by
    change some (StepTarget.offset (if (zopz0zI_u (s.read (.Regidx 13)) (s.read (.Regidx 5))) then 472 else 464), s) = _
    rw [branch115]
    rfl
  refine ⟨s,?_,?_⟩
  · refine Walk.step (j := 118) (t := s) (by decide) (by decide) step115 ?_
    exact Walk.done
  · change (s.read (.Regidx 13)) = r13 ∧
      (s.read (.Regidx 12)) = r12 ∧
      (s.read (.Regidx 28)) = r28
    rw [ e13, e12, e28]
    exact ⟨rfl,rfl,rfl⟩

theorem overflow (r13 r12 r28 r5 : Word)
    (h115 : (zopz0zI_u r13 r5) = false) :
    Flow 115 118 3 (at115 r13 r12 r28 r5)
      (at118 r5 5#64 r28) := by
  refine ⟨[115, 116, 117],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e12,e28,e5⟩ := hs
  have branch115 : (zopz0zI_u (s.read (.Regidx 13)) (s.read (.Regidx 5))) = false := by rw [e13, e5]; exact h115
  have step115 : scalarStep (ScoreMeshLeave.RISCV64.siteAt 115) s = some (.offset 464, s) := by
    change some (StepTarget.offset (if (zopz0zI_u (s.read (.Regidx 13)) (s.read (.Regidx 5))) then 472 else 464), s) = _
    rw [branch115]
    rfl
  let s116 := s.write (.Regidx 13) ((s.read (.Regidx 5)) + 0#64)
  let s117 := s116.write (.Regidx 12) 5#64
  refine ⟨s117,?_,?_⟩
  · refine Walk.step (j := 116) (t := s) (by decide) (by decide) step115 ?_
    refine Walk.step (j := 117) (t := s116) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 118) (t := s117) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change ((s.read (.Regidx 5)) + 0#64) = r5 ∧
      5#64 = 5#64 ∧
      (s.read (.Regidx 28)) = r28
    repeat rw [BitVec.add_zero]
    rw [ e28, e5]
    exact ⟨rfl,rfl,rfl⟩

theorem packSign (r13 r12 r28 : Word) :
    Flow 118 137 3 (at118 r13 r12 r28)
      (at137 (r13 ||| (r28 <<< (63 : Nat))) r12) := by
  refine ⟨[118, 119, 120],by decide,fun s hs => ?_⟩
  obtain ⟨e13,e12,e28⟩ := hs
  let s118 := s.write (.Regidx 28) ((s.read (.Regidx 28)) <<< (63 : Nat))
  let s119 := s118.write (.Regidx 13) ((s.read (.Regidx 13)) ||| ((s.read (.Regidx 28)) <<< (63 : Nat)))
  refine ⟨s119,?_,?_⟩
  · refine Walk.step (j := 119) (t := s118) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 120) (t := s119) (by decide) (by decide) rfl ?_
    refine Walk.step (j := 137) (t := s119) (by decide) (by decide) rfl ?_
    exact Walk.done
  · change ((s.read (.Regidx 13)) ||| ((s.read (.Regidx 28)) <<< (63 : Nat))) = (r13 ||| (r28 <<< (63 : Nat))) ∧
      (s.read (.Regidx 12)) = r12
    rw [ e13, e12, e28]
    exact ⟨rfl,rfl⟩

end Libp2p.ScoreMeshLeave.RISCV64.Sum
