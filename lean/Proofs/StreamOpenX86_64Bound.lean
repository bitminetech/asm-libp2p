import Requirements.StreamOpenX86_64Equal
import Proofs.StreamOpenX86_64Calls

namespace Libp2p.StreamOpen.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request}

theorem boundPiece {k : Block} (h : Piece r b s q t u k) : WithinBudget r b q t u k := by
  cases k with
  | code => exact Nat.le_refl _
  | alloc =>
    obtain ⟨x,_,lim,det⟩ := StreamNew.X86_64.equal.termination _ _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | greet =>
    obtain ⟨x,_,lim,det⟩ := StreamMsOut.X86_64.equal.termination _ _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | offer =>
    obtain ⟨x,_,lim,det⟩ := StreamPropose.X86_64.equal.termination _ _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | dispose =>
    obtain ⟨x,_,det,lim⟩ := StreamFree.X86_64.equal.termination _ _ _ _ h.2.1
    cases det _ h.2.2
    exact lim
  | drop =>
    obtain ⟨x,_,lim,_,det⟩ := HeapFree.X86_64.equal.termination _ _ _ _ h.2.1
    cases det _ h.2.2
    exact lim

theorem boundChain {ks : List Block} (h : Chain r b s q t u ks) :
    Bounded r b s q t u ks (ks.map (budget q)).sum := by
  induction ks generalizing t with
  | nil => exact ⟨h,rfl⟩
  | cons k ks ih =>
    obtain ⟨v,p,d⟩ := h
    exact ⟨v,_,p,boundPiece p,ih d,by simp⟩

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.StreamOpen.X86_64
