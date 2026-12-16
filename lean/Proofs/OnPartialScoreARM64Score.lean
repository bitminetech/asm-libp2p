import Proofs.OnPartialScoreARM64Callees
namespace Libp2p.OnPartialScore.ARM64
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


theorem deliverScore (e : CallBoundary b s q) (good : connected q) (f : found q) (ac : accept q)
    (h : Held s u)
    (atSite : AtCall s u (b-12608) (b+140) (ptr s) (frame s+40) (accepted s q)) :
    ∃ t, Piece b s q u t .deliver ∧ Resume s t (b+140) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.fpsr = nextFlags s q := by
  have v := (validScores e.valid good f).1
  have ent := e.acceptEntry good f ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreDelivery.ARM64.verified ent
  refine ⟨t,⟨good,f,ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,deliveryResume h atSite abi,?_⟩
  have ctr := congrArg State.fpsr h.2.1
  change u.fpsr = s.fpsr at ctr
  have st := preparedSafe s q
  change t.mem = ScoreDelivery.reference .arm64 Memory.write64 (ptr u) (delivery q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have gate : connected q ∧ found q := ⟨good,f⟩
  unfold reference at same
  rw [if_pos gate,if_pos ac,if_pos gate,if_pos ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_pos gate,if_pos ac]
  refine ⟨positive (restStack st q) v,same,?_⟩
  unfold ScoreDelivery.ARM64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_pos ac,← ctr]
  exact fp

theorem invalidScore (e : CallBoundary b s q) (good : connected q) (f : found q) (ac : ¬accept q)
    (h : Held s u)
    (atSite : AtCall s u (b+1952) (b+148) (ptr s) (frame s+40) (rejected s q)) :
    ∃ t, Piece b s q u t .invalid ∧ Resume s t (b+148) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.fpsr = nextFlags s q := by
  have v := (validScores e.valid good f).2
  have ent := e.rejectEntry good f ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreInvalid.ARM64.verified ent
  refine ⟨t,⟨good,f,ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,invalidResume h atSite abi,?_⟩
  have ctr := congrArg State.fpsr h.2.1
  change u.fpsr = s.fpsr at ctr
  have st := preparedSafe s q
  change t.mem = ScoreInvalid.reference .arm64 Memory.write64 (ptr u) (reject q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have gate : connected q ∧ found q := ⟨good,f⟩
  unfold reference at same
  rw [if_pos gate,if_neg ac,if_pos gate,if_neg ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_pos gate,if_neg ac]
  refine ⟨negative (restStack st q) v,same,?_⟩
  unfold ScoreInvalid.ARM64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_neg ac,← ctr]
  exact fp

end Libp2p.OnPartialScore.ARM64
