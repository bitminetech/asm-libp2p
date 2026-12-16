import Proofs.GSRpcARM64Memory
namespace Libp2p.GSRpc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem tailWord (e : CallBoundary b s q) (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 40) :
    peek (allocated s q) ((arg s)+word j) =
      peek (poke (spills s) ((arg s)+32) (body q)) ((arg s)+word j) := by
  have req := fun a (h : AtByte ((arg s)+word j) 8 a) => requestRange (s:=s) hi h
  have away : ∀ a, AtByte ((arg s)+word j) 8 a → ¬AtByte (arg s) 8 a ∧ ¬stateBytes s q a := by
    intro a h
    refine ⟨?_,fun st => e.unaliased a (.inr st) (req a h)⟩
    simpa [word,GSAlloc.word] using separateWords hi (j:=0) (by decide) (by omega) h
  rw [unchangedByAlloc e away]
  unfold saved
  unfold prepare
  exact freshWord (y:=(arg s)+8) (word (total q)) (fun _ h => separateWords hi (j:=8) (by decide) (by omega) h)

theorem originalWord (e : CallBoundary b s q) (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 32) :
    peek (allocated s q) ((arg s)+word j) = peek s.mem ((arg s)+word j) := by
  rw [tailWord e j lo (by omega)]
  exact (freshWord (m:=spills s) (y:=(arg s)+32) (body q) (fun _ h =>
    separateWords (by omega) (j:=32) (by decide) (by omega) h)).trans
    (prior e (fun _ h => requestRange (j:=j) (by omega) h))

theorem bodyRead (e : CallBoundary b s q) : peek (allocated s q) ((arg s)+32) = body q :=
  (tailWord e 32 (by decide) (by decide)).trans (readWordWrite _ _ _)

theorem pieces (e : CallBoundary b s q) {m : Memory} (h : Stable (stateBytes s q) (allocated s q) m) :
    peek m ((arg s)+24) = q.field ∧ peek m ((arg s)+16) = q.length := by
  have atWord (j : Nat) (lo : 16 ≤ j) (hi : j+8 ≤ 32) :
      peek m ((arg s)+word j) = peek s.mem ((arg s)+word j) := by
    refine (kept h ?_).trans (originalWord e j lo hi)
    exact fun a ha st => e.unaliased a (.inr st) (requestRange (j:=j) (by omega) ha)
  exact ⟨(atWord 24 (by decide) (by decide)).trans e.fields.field,
    (atWord 16 (by decide) (by decide)).trans e.fields.length⟩

theorem localLoad (e : CallBoundary b s q) {x : Word} (here : ∀ a, AtByte x 8 a → localBytes s a)
    : peek (allocated s q) x = peek (spills s) x := by
  have away (a : Word) (h : AtByte x 8 a) := e.unaliased a (.inl (here a h))
  rw [unchangedByAlloc e (x:=x) (fun a ha =>
    ⟨fun z => away a ha (baseRange z),fun z => e.disjoint a z (here a ha)⟩)]
  unfold saved
  unfold prepare
  refine Eq.trans (freshWord (y:=(arg s)+8) (word (total q))
    (fun a ha h => away a ha (requestRange (j:=8) (by decide) h))) ?_
  exact freshWord (y:=(arg s)+32) (body q)
    (fun a ha h => away a ha (requestRange (j:=32) (by decide) h))

theorem pointers (e : CallBoundary b s q) :
    peek (allocated s q) (frame s+16) = (ptr s) ∧ peek (allocated s q) (frame s+24) = (arg s) := by

  rw [localLoad e (x:=frame s+16) (fun _ h => stackRange (j:=16) (by decide) h),
    localLoad e (x:=frame s+24) (fun _ h => stackRange (j:=24) (by decide) h)]
  unfold spills
  refine ⟨?_,readWordWrite _ _ _⟩
  refine Eq.trans (freshWord (y:=frame s+24) (arg s) ?_) (readWordWrite _ _ _)
  exact fun _ h => separateWords (p:=frame s) (i:=16) (j:=24) (by decide) (by decide) (by decide) h

end Libp2p.GSRpc.ARM64
