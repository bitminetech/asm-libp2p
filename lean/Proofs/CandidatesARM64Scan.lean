import Proofs.CandidatesARM64ScanStart
import Proofs.CandidatesARM64ScanCheck
import Proofs.CandidatesARM64Filter
import Proofs.CandidatesARM64Advance
import Proofs.CandidatesARM64Emit
import Proofs.CandidatesARM64Finish
namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Index} {i j : Nat}

theorem scan (e : CallBoundary b s q) (le : i ≤ q.count) :
    ∃ t m, Segment b s (rounds b s q i) t ∧
      Frame b s t q m 8 i (selected q i).length ∧ Data s q (selected q i) m := by
  induction i with
  | zero =>
    obtain ⟨t,run,h⟩ := startRun e
    refine ⟨t,s.mem,run,h,Stable.refl _ _,?_,Nat.zero_le _⟩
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

end Libp2p.Candidates.ARM64
