import Requirements.GossipPeerUpARM64Equal
import Proofs.GossipPeerUpARM64Verified

namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {b : Word} {s t u : State} {q : Request}

theorem pieceUnique {k : Block} {x : State}
    (h : Piece b s q x t k) (g : Piece b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,_,det,_⟩ := DwRing.ARM64.equal.termination _ _ h.2.1
    exact (det _ h.2.2.2).trans (det _ g.2.2.2).symm
  | resolve =>
    obtain ⟨_,_,_,_,det,_⟩ := StreamIndex.ARM64.equal.termination _ _ h.2.1
    exact (det _ h.2.2.2).trans (det _ g.2.2.2).symm
  | wipe => exact (Zero.ARM64.Observed.deterministic h.2.2 g.2.2).2
  | attempt => exact StreamOpen.ARM64.chainUnique h.2.2 g.2.2

theorem chainUnique {ks : List Block} {x : State}
    (h : Chain b s q x t ks) (g : Chain b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d


theorem boundPiece (e : CallBoundary b s q) {k : Block} (h : Piece b s q t u k) : WithinBudget b q t u k := by
  cases k with
  | code | lookup | resolve => exact Nat.le_refl _
  | attempt => exact StreamOpen.ARM64.boundChain h.2.2
  | wipe =>
    obtain ⟨_,_,_,_,bound⟩ := Zero.ARM64.equal.termination _ _ _ h.2.1
    rw [jobAtCall e h.1] at bound
    simp only [zeroJob, bytesLimit e.valid] at bound
    exact bound

theorem boundChain (e : CallBoundary b s q) {ks : List Block} (h : Chain b s q t u ks) :
    Bounded b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece e p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.GossipPeerUp.ARM64
