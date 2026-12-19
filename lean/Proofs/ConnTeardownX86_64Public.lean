import Proofs.ConnTeardownX86_64Match

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {xs ys : RouteLog} {f g : Cpu}

theorem StreamsRun.pair {rs : List StreamKill.Request}
    (x : StreamsRun rights c rs s t xs) (y : StreamsRun rights c rs f g ys) : StreamPairs rights c rs xs ys := by
  induction rs generalizing s f xs ys with
  | nil =>
    rw [StreamsRun] at x y
    rw [x.2,y.2,StreamPairs]
    trivial
  | cons w ws ih =>
    rw [StreamsRun] at x y
    obtain ⟨_,_,_,_,_,a,_,b,rfl⟩ := x
    obtain ⟨_,_,_,_,_,j,_,k,rfl⟩ := y
    exact ⟨a.pair j,ih b k⟩

theorem DialRun.pair {m n : Option Checkpoint}
    (x : DialRun rights c s t m) (y : DialRun rights c f g n) : RoutePairs rights c m.toList n.toList := by
  unfold DialRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    obtain ⟨_,_,_,a,_,rfl⟩ := x
    obtain ⟨_,_,_,j,_,rfl⟩ := y
    exact a.pair j
  rw [if_neg h] at y
  rw [x.2,y.2]
  trivial

theorem MatchedRun.pair (x : MatchedRun rights c s t xs) (y : MatchedRun rights c f g ys) :
    RoutePairs rights c xs ys := by
  obtain ⟨_,_,_,_,_,a,rfl,d⟩ := x
  obtain ⟨_,_,_,_,_,j,rfl,l⟩ := y
  rw [RoutePairs]
  refine ⟨a.pair j,?_⟩
  split <;> rename_i h
  · rw [if_pos h] at d l
    exact d.2.1.pair l.2.1
  rw [if_neg h] at d l
  exact d.2.1.pair l.2.1

theorem RouteRun.pair (x : RouteRun rights c s t xs) (y : RouteRun rights c f g ys) :
    RoutePairs rights c xs ys := by
  obtain ⟨_,_,b⟩ := x
  obtain ⟨_,_,k⟩ := y
  split at b <;> rename_i h
  · rw [if_pos h] at k
    obtain ⟨_,p1,rfl⟩ := b
    obtain ⟨_,p2,rfl⟩ := k
    exact p1.pair p2
  rw [if_neg h] at k
  obtain ⟨_,_,d⟩ := b
  obtain ⟨_,_,l⟩ := k
  split at d <;> rename_i cond
  · rw [if_pos cond] at l
    rw [d.2,l.2]
    trivial
  rw [if_neg cond] at l
  exact d.pair l

theorem Execution.pair {x y : Report} (a : Execution rights c s x t) (b : Execution rights c f y g) :
    SameTrace rights c x y := by
  obtain ⟨_,_,_,_,_,ax,bx,dx,_⟩ := a
  obtain ⟨_,_,_,_,_,ay,yb,dy,_⟩ := b
  exact ⟨ax.pair ay,bx.pair yb,dx.2.1.pair dy.2.1⟩

theorem publicTrace : PublicTraceClaim := by
  intro rights c s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.ConnTeardown.X86_64
