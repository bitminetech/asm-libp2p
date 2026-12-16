import Proofs.ScoreDuplicateARM64Callees
namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem deliverScore (e : CallBoundary b s q) (ac : accept q)
    (h : Held s u)
    (atSite : AtCall s u (b-224) (b+128) (ptr s) (frame s+40) (accepted s q)) :
    ∃ t, Piece b s q u t .deliver ∧ Resume s t (b+128) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.fpsr = nextFlags s q := by
  have v := e.valid.deliver
  have ent := e.acceptEntry ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreDelivery.ARM64.verified ent
  refine ⟨t,⟨ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,deliveryResume h atSite abi,?_⟩
  have ctr := congrArg State.fpsr h.2.1
  change u.fpsr = s.fpsr at ctr
  have st := preparedSafe s q 0
  change t.mem = ScoreDelivery.reference .arm64 Memory.write64 (ptr u) (delivery q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have nr : ¬record q := by
    intro h
    have e0 := h.1
    have e1 : q.status = 1 := ac.1
    rw [e0] at e1
    contradiction
  have gate : accept q ∨ penalize q := .inl ac
  unfold reference at same
  rw [if_neg nr,if_pos ac,if_neg nr,if_pos ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_neg nr,if_pos ac]
  refine ⟨positive (restStack st q) v,same,?_⟩
  unfold ScoreDelivery.ARM64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_pos ac,← ctr]
  exact fp

theorem invalidScore (e : CallBoundary b s q) (ac : penalize q)
    (h : Held s u)
    (atSite : AtCall s u (b+14336) (b+156) (ptr s) (frame s+40) (rejected s q)) :
    ∃ t, Piece b s q u t .invalid ∧ Resume s t (b+156) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.fpsr = nextFlags s q := by
  have v := e.valid.invalid
  have ent := e.rejectEntry ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreInvalid.ARM64.verified ent
  refine ⟨t,⟨ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,invalidResume h atSite abi,?_⟩
  have ctr := congrArg State.fpsr h.2.1
  change u.fpsr = s.fpsr at ctr
  have st := preparedSafe s q 1
  change t.mem = ScoreInvalid.reference .arm64 Memory.write64 (ptr u) (reject q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have nr : ¬record q := by
    intro h
    have e0 := h.1
    have e1 : q.status = 2 := ac
    rw [e0] at e1
    contradiction
  have gate : accept q ∨ penalize q := .inr ac
  have na : ¬accept q := by
    intro h
    have a := h.1
    rw [show q.status = 2 from ac] at a
    contradiction
  unfold reference at same
  rw [if_neg nr,if_neg na,if_pos ac,if_neg nr,if_neg na,if_pos ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_neg nr,if_neg na,if_pos ac]
  refine ⟨negative (restStack st q) v,same,?_⟩
  unfold ScoreInvalid.ARM64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_neg na,← ctr]
  exact fp

end Libp2p.ScoreDuplicate.ARM64
