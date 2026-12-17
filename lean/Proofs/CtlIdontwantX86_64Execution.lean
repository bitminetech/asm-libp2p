import Requirements.CtlIdontwantX86_64Equal
import Proofs.CtlIdontwantX86_64Start
import Proofs.CtlIdontwantX86_64Search
import Proofs.CtlIdontwantX86_64Return
import Proofs.CtlIdontwantX86_64Flow
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

open SeenFind (AtByte)
variable {left head : Word} {o : Response}


theorem executeBody {xs : List Round} (e : Boundary r b s q) (sch : Schedule q xs) :
    ∃ u, Segment r b s (openTrace b s q ++ xs.flatMap (roundTrace b s q)) u ∧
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

theorem execute {xs : List Round} (e : Boundary r b s q) (sch : Schedule q xs) :
    ∃ u, Run r b s u q ∧ Segment r b s (events b s q xs) u ∧ Preserved s u ∧
      u.regs.rax = 0 ∧ u.mem = result s q ∧ Footprint s u q := by
  obtain ⟨t,body,stop,left,head,z⟩ := executeBody e sch
  obtain ⟨u,ret,zero,mem,abi⟩ := returnZero e stop z
  have seg : Segment r b s (events b s q xs) u := body.append ret
  refine ⟨u,⟨xs,sch,seg,abi.2.1⟩,seg,abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact z.safe

end Libp2p.CtlIdontwant.X86_64
