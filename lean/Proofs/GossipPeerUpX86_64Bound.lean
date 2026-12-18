import Requirements.GossipPeerUpX86_64Equal
import Proofs.GossipPeerUpX86_64Verified

namespace Libp2p.GossipPeerUp.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request}

private theorem zeroUnique {pc stop : Val} {is : List Zero.X86_64.Site}
    {xs ys : List Observation} (h : Zero.X86_64.Observed pc stop is xs s t)
    (g : Zero.X86_64.Observed pc stop is ys s u) : t = u := by
  induction h generalizing u ys with
  | done => cases g; rfl
  | next _ _ _ _ _ ih => cases g with | next _ _ _ _ z => exact ih z

theorem pieceUnique {k : Block} {x : Cpu}
    (h : Piece r b s q x t k) (g : Piece r b s q x u k) : t = u := by
  cases k with
  | code => exact segment_unique h g rfl
  | lookup =>
    obtain ⟨_,_,_,_,det,_⟩ := DwRing.X86_64.equal.termination _ _ h.2.1
    exact (det _ h.2.2.2).trans (det _ g.2.2.2).symm
  | resolve =>
    obtain ⟨_,_,_,_,det,_⟩ := StreamIndex.X86_64.equal.termination _ _ h.2.1
    exact (det _ h.2.2.2).trans (det _ g.2.2.2).symm
  | wipe => exact zeroUnique h.2.2 g.2.2
  | attempt => exact StreamOpen.X86_64.chainUnique h.2.2 g.2.2

theorem chainUnique {ks : List Block} {x : Cpu}
    (h : Chain r b s q x t ks) (g : Chain r b s q x u ks) : t = u := by
  induction ks generalizing x with
  | nil => exact Eq.trans (Eq.symm h) g
  | cons k ks ih =>
    obtain ⟨v,p,l⟩ := h
    obtain ⟨w,p',d⟩ := g
    cases pieceUnique p p'
    exact ih l d


theorem boundPiece (e : Boundary r b s q) {k : Block} (h : Piece r b s q t u k) : WithinBudget r b q t u k := by
  cases k with
  | code | lookup | resolve => exact Nat.le_refl _
  | attempt => exact StreamOpen.X86_64.boundChain h.2.2
  | wipe =>
    obtain ⟨_,_,_,_,bound⟩ := Zero.X86_64.equal.termination _ _ _ h.2.1
    rw [jobAtCall e h.1] at bound
    simp only [zeroJob, bytesLimit e.valid] at bound
    exact bound

theorem boundChain (e : Boundary r b s q) {ks : List Block} (h : Chain r b s q t u ks) :
    Bounded r b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece e p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.GossipPeerUp.X86_64
