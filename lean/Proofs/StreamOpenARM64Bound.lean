import Requirements.StreamOpenARM64Equal
import Proofs.StreamOpenARM64Calls

namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {b : Word} {s t u : State} {q : Request}

theorem boundPiece {k : Block} (h : Piece b s q t u k) : WithinBudget b q t u k := by
  cases k with
  | code => exact Nat.le_refl _
  | alloc =>
    obtain ⟨x,_,lim,det⟩ := StreamNew.ARM64.equal.termination _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | greet =>
    obtain ⟨x,_,lim,det⟩ := StreamMsOut.ARM64.equal.termination _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | offer =>
    obtain ⟨x,_,lim,det⟩ := StreamPropose.ARM64.equal.termination _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | dispose =>
    obtain ⟨x,_,det,lim⟩ := StreamFree.ARM64.equal.termination _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | drop =>
    obtain ⟨x,_,lim,_,det⟩ := HeapFree.ARM64.equal.termination _ _ _ h.2.1
    cases det _ h.2.2
    exact lim

theorem boundChain {ks : List Block} (h : Chain b s q t u ks) :
    Bounded b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.StreamOpen.ARM64
