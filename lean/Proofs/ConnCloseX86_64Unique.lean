import Proofs.ConnCloseX86_64Complete

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem HandleRun.unique (x : HandleRun c s t) (y : HandleRun c s u) : t = u := by
  obtain ⟨_,_,_,_,det⟩ := ConnHandle.X86_64.equal.termination _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem SendRun.unique (x : SendRun rights c s t) (y : SendRun rights c s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := ConnSendClose.X86_64.equal.termination _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem RouteRun.unique {a b : Report} (x : RouteRun rights c s a t) (y : RouteRun rights c s b u) : t = u := by
  unfold RouteRun at x y
  by_cases live : active c.a.q
  · rw [if_pos live] at x y
    obtain ⟨⟨⟨_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩,_,f,g,h,j,k,l,_⟩ := x
    obtain ⟨⟨⟨_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩,_,f',g',h',j',k',l',_⟩ := y
    dsimp only at f g h j k l f' g' h' j' k' l'
    cases segment_unique f f' rfl
    cases g.ran.unique g'.ran
    cases segment_unique h h' rfl
    cases j.unique j'
    cases segment_unique k k' rfl
    exact l.unique l'
  rw [if_neg live] at x y
  exact x.2.symm.trans y.2

theorem Execution.unique {a b : Report} (x : Execution rights c s a t) (y : Execution rights c s b u) : t = u := by
  obtain ⟨_,_,l,r,last⟩ := x
  obtain ⟨_,_,l',r',last'⟩ := y
  cases segment_unique l l' rfl
  cases r.unique r'
  exact segment_unique last last' rfl


end Libp2p.ConnClose.X86_64
