import Proofs.ConnTeardownRISCV64Match
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {xs ys : RouteLog} {f g : Machine}

theorem StreamsRun.pair {rs : List StreamKill.Request}
    (x : StreamsRun c p rs s t xs) (y : StreamsRun c p rs f g ys) : StreamPairs c p rs xs ys := by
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
    (x : DialRun c p s t m) (y : DialRun c p f g n) : RoutePairs c p m.toList n.toList := by
  unfold DialRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    obtain ⟨_,_,_,a,_,rfl⟩ := x
    obtain ⟨_,_,_,j,_,rfl⟩ := y
    exact a.pair j
  rw [if_neg h] at y
  rw [x.2,y.2]
  trivial

theorem MatchedRun.pair (x : MatchedRun c p s t xs) (y : MatchedRun c p f g ys) :
    RoutePairs c p xs ys := by
  obtain ⟨_,_,_,_,_,a,rfl,d⟩ := x
  obtain ⟨_,_,_,_,_,j,rfl,l⟩ := y
  rw [RoutePairs]
  refine ⟨a.pair j,?_⟩
  split <;> rename_i h
  · rw [if_pos h] at d l
    exact d.2.1.pair l.2.1
  rw [if_neg h] at d l
  exact d.2.1.pair l.2.1

theorem RouteRun.pair (x : RouteRun c p s t xs) (y : RouteRun c p f g ys) :
    RoutePairs c p xs ys := by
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

theorem Execution.pair {x y : Report} (a : Execution c p s x t) (b : Execution c p f y g) :
    SameTrace c p x y := by
  obtain ⟨_,_,_,_,_,ax,bx,dx,_⟩ := a
  obtain ⟨_,_,_,_,_,ay,yb,dy,_⟩ := b
  exact ⟨ax.pair ay,bx.pair yb,dx.2.1.pair dy.2.1⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.ConnTeardown.RISCV64
