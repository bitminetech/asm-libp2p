import Proofs.CandidatesX86_64ScanStart
import Proofs.CandidatesX86_64ScanCheck
import Proofs.CandidatesX86_64Filter
import Proofs.CandidatesX86_64Advance
import Proofs.CandidatesX86_64Emit
import Proofs.CandidatesX86_64Finish
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Index} {i j : Nat}

theorem scan (e : Boundary r b s q) (le : i ≤ q.count) :
    ∃ t m, Segment r b s (rounds b s q i) t ∧
      Frame b s t q m 12 i (selected q i).length ∧ Data s q (selected q i) m := by
  induction i with
  | zero =>
    obtain ⟨t,run,h⟩ := startRun e
    refine ⟨t,s.mem,run,h,fun _ _ => rfl,?_,Nat.zero_le _⟩
    intro k x hk
    simp [selected_zero] at hk
  | succ i ih =>
    have fit : i < q.count := le
    obtain ⟨t,m,prior,frame,z⟩ := ih (Nat.le_of_lt fit)
    obtain ⟨v,check,hv⟩ := checkRun e frame z (word_lt fit e.valid.capacity)
    obtain ⟨w,test,hw⟩ := statusFilter e fit hv z
    rw [rounds,selected_step]
    unfold visit
    simp only [accepted] at hw
    by_cases take : accepts q (q.rows i)
    · simp only [if_pos take] at hw ⊢
      have room := Nat.lt_of_le_of_lt (selected_bound q i) fit
      obtain ⟨u,emit,hu⟩ := emitRun e hw z rfl room
      have data := Data.append e z rfl room (BitVec.ofNat 32 i)
      obtain ⟨x,advance,hx⟩ := nextRun e hu data
      refine ⟨x,_,prior.append (check.append (test.append (emit.append advance))),?_,data⟩
      simpa only [List.length_append,List.length_cons,List.length_nil] using hx
    · simp only [if_neg take] at hw ⊢
      obtain ⟨u,advance,hu⟩ := nextRun e hw z
      exact ⟨u,m,prior.append (check.append (test.append advance)),hu,z⟩

end Libp2p.Candidates.X86_64
