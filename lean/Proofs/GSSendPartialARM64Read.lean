import Proofs.GSSendPartialARM64Reserve
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem stackAway (e : CallBoundary b s q) (j : Nat) (ok : j+8 ≤ 48) {x : Word}
    (h : AtByte (frame s+word j) 8 x) : ¬work s q x := by
  have loc := stackRange (s:=s) ok h
  rintro (z|z|z)
  · exact (e.inner x z).1 loc
  · exact e.disjoint x z loc
  apply e.unaliased _ (.inl loc)
  obtain ⟨⟨i,hi⟩,rfl⟩ := z; exact ⟨⟨i,by omega⟩,rfl⟩

theorem savedWork (s : State) (q : Request) : Stable (requestBytes s) (spills s) (saved s q) := by
  unfold saved prepare
  apply changed
  · apply changed
    · exact unchanged _ _
    exact fun _ h => requestRange (j:=16) (by decide) h
  exact fun _ h => requestRange (j:=24) (by decide) h

theorem stackRead (e : CallBoundary b s q) (h : Reserved b s q) (j : Nat) (ok : j+8 ≤ 48) :
    peek (allocated b s q) (frame s+word j) = peek (spills s) (frame s+word j) := by
  refine (kept h.stable (fun _ z => stackAway e j ok z)).trans ?_
  exact kept (savedWork s q) (fun x z => e.unaliased x (.inl (stackRange ok z)))

theorem pointers (e : CallBoundary b s q) (h : Reserved b s q) :
    peek (allocated b s q) (frame s+16) = (ptr s) ∧ peek (allocated b s q) (frame s+24) = (arg s) := by
  refine ⟨(stackRead e h 16 (by decide)).trans ?_,(stackRead e h 24 (by decide)).trans ?_⟩
  all_goals unfold spills
  · refine (freshWord (x:=frame s+16) (y:=frame s+32) (eventPtr s) ?_).trans ?_
    · exact fun _ h => apart (p:=frame s) (i:=16) (j:=32) (by decide) (by decide) (by decide) h
    refine Eq.trans (freshWord (y:=frame s+24) (arg s) ?_) (readWordWrite _ _ _)
    exact fun _ h => apart (p:=frame s) (i:=16) (j:=24) (by decide) (by decide) (by decide) h
  refine (freshWord (x:=frame s+24) (y:=frame s+32) (eventPtr s) ?_).trans (readWordWrite _ _ _)
  exact fun _ h => apart (p:=frame s) (i:=24) (j:=32) (by decide) (by decide) (by decide) h

theorem eventSaved (e : CallBoundary b s q) (h : Reserved b s q) :
    peek (allocated b s q) (frame s+32) = eventPtr s := by
  change peek _ (frame s + word 32) = _
  rw [stackRead e h 32 (by decide),spills]
  exact readWordWrite _ _ _


end Libp2p.GSSendPartial.ARM64
