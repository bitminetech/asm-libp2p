import Requirements.CtlIdontwantARM64Equal
import Proofs.CtlIdontwantARM64Start
import Proofs.CtlIdontwantARM64Search
import Proofs.CtlIdontwantARM64Return
import Proofs.CtlIdontwantARM64Flow
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


open SeenFind (AtByte)
variable {left head : Word} {o : Response}


theorem executeBody {xs : List Round} (e : CallBoundary b s q) (sch : Schedule q xs) :
    ∃ u, Segment b s (openTrace b s q ++ xs.flatMap (roundTrace b s q)) u ∧
      Finished b s u q (result s q) := by
  have z := initialReady e
  unfold Schedule at sch
  unfold openTrace result reference
  by_cases slots : q.slots = 0
  · have no : ¬heard q := fun h => h.1 slots
    simp only [no,false_and,if_false] at sch
    subst xs
    obtain ⟨u,run,done⟩ := disabled slots e
    simp only [if_pos slots,if_neg no,List.flatMap_nil,List.append_nil]
    exact ⟨u,run,done,_,_,z⟩
  rw [if_neg slots]
  by_cases cap : q.count < q.maxMessages
  · have yes : heard q := ⟨slots,cap⟩
    rw [if_pos cap,if_pos yes]
    obtain ⟨v,a,check⟩ := countOne slots cap e
    have zm := z.setCount (laws e)
    by_cases emptyBudget : q.budget = 0
    · simp only [emptyBudget,ne_eq,not_true_eq_false,and_false,if_false] at sch
      subst xs
      obtain ⟨u,d,done⟩ := depleted emptyBudget e check zm
      have noIds : selected q = [] := by rw [selected,emptyBudget,noBudget]
      simp only [if_pos emptyBudget,noIds,applyIDs,List.flatMap_nil,List.append_nil]
      exact ⟨u,a.append d,done,_,_,zm⟩
    rw [if_pos (show heard q ∧ q.budget ≠ 0 from ⟨yes,emptyBudget⟩)] at sch
    obtain ⟨w,d,start⟩ := available emptyBudget e check zm
    obtain ⟨x,d1,first⟩ := startParser e start zm
    obtain ⟨u,tail,done⟩ := executeSearch e (e.headBound slots) (Nat.zero_le _) first zm sch.1
    rw [if_neg emptyBudget]
    exact ⟨u,((a.append d).append d1).append tail,done⟩
  have no : ¬heard q := fun h => cap h.2
  simp only [no,false_and,if_false] at sch
  subst xs
  obtain ⟨u,run,done⟩ := atLimit slots cap e
  simp only [if_neg cap,if_neg no,List.flatMap_nil,List.append_nil]
  exact ⟨u,run,done,_,_,z⟩

theorem execute {xs : List Round} (e : CallBoundary b s q) (sch : Schedule q xs) :
    ∃ u, Run b s u q ∧ Segment b s (events b s q xs) u ∧ Preserved s u ∧
      ptr u = 0 ∧ u.mem = result s q ∧ Footprint s u q := by
  obtain ⟨t,body,stop,left,head,z⟩ := executeBody e sch
  obtain ⟨u,ret,zero,mem,abi⟩ := returnZero e stop z
  have seg : Segment b s (events b s q xs) u := body.append ret
  refine ⟨u,⟨xs,sch,seg,abi.1⟩,seg,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact ⟨z.safe.1,z.safe.2.2.2⟩

end Libp2p.CtlIdontwant.ARM64
