import Proofs.OnUnsubscribeARM64Complete

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

variable {v : State}

variable {l r : LeaveTrace}

theorem LeaveRun.unique (x : LeaveRun c i j s t l)
    (y : LeaveRun c i j s u r) : t = u := by
  exact MeshRemove.ARM64.unique x.ran y.ran

theorem LeaveRun.traceEq (x : LeaveRun c i j s t l)
    (y : LeaveRun c i j u v r) : l = r := by
  obtain ⟨_,_,_,_,eq⟩ := MeshRemove.ARM64.publicTrace _ _ _ _ x.entry y.entry
    (x.site.stack.trans y.site.stack.symm)
    (x.site.cell.trans y.site.cell.symm)
    (x.site.topic.trans y.site.topic.symm)
    (x.site.time.trans y.site.time.symm)
    (x.site.scoring.trans y.site.scoring.symm)
  exact x.events.trans (eq.trans y.events.symm)

theorem PruneRun.traceEq {xs ys : PruneTrace} (x : PruneRun c j s t xs)
    (y : PruneRun c j u v ys) : xs = ys := by
  rw [x.events,y.events]
  exact PruneTo.ARM64.traceEq _ _ (x.site.state.trans y.site.state.symm)
    (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)

theorem AnnounceRun.traceEq {xs ys : AnnounceTrace} (x : AnnounceRun c i s t xs)
    (y : AnnounceRun c i u v ys) : xs = ys := by
  rw [x.events,y.events]
  exact GSAnnounce.ARM64.traceEq _ _ (x.site.state.trans y.site.state.symm)
    (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)

theorem Departure.unique {xs ys : RowTrace} (x : Departure c i j s t xs)
    (y : Departure c i j s u ys) : t = u := by
  unfold Departure at x y
  split at x <;> rename_i cond
  · rw [if_pos cond] at y
    obtain ⟨_,_,_,_,_,_,a,b,d,e,f,_⟩ := x
    obtain ⟨_,_,_,_,_,_,g,h,k,m,n,_⟩ := y
    cases segment_unique a g rfl
    cases PruneTo.ARM64.unique b.ran h.ran
    cases segment_unique d k rfl
    cases e.unique m
    exact segment_unique f n rfl
  · rw [if_neg cond] at y
    exact x.1.trans y.1.symm

theorem Departure.traceEq {xs ys : RowTrace} (x : Departure c i j s t xs)
    (y : Departure c i j u v ys) : xs = ys := by
  unfold Departure at x y
  split at x <;> rename_i cond
  · rw [if_pos cond] at y
    obtain ⟨_,_,_,_,_,_,_,b,_,e,_,rfl⟩ := x
    obtain ⟨_,_,_,_,_,_,_,h,_,m,_,rfl⟩ := y
    rw [b.traceEq h,e.traceEq m]
  · rw [if_neg cond] at y
    exact x.2.trans y.2.symm

variable {n : Nat} {xs ys : List RowTrace}

theorem PeersRun.unique (x : PeersRun c i n j s t xs)
    (y : PeersRun c i n j s u ys) : t = u := by
  induction n generalizing j s xs ys with
  | zero =>
    rw [PeersRun] at x y
    exact segment_unique x.1 y.1 rfl
  | succ n ih =>
    rw [PeersRun] at x y
    obtain ⟨_,_,_,_,_,a,b,d,e,_⟩ := x
    obtain ⟨_,_,_,_,_,f,g,h,k,_⟩ := y
    cases segment_unique a f rfl
    cases b.unique g
    cases segment_unique d h rfl
    exact ih e k

theorem PeersRun.traceEq (x : PeersRun c i n j s t xs)
    (y : PeersRun c i n j u v ys) : xs = ys := by
  induction n generalizing j s u xs ys with
  | zero =>
    rw [PeersRun] at x y
    exact x.2.trans y.2.symm
  | succ n ih =>
    rw [PeersRun] at x y
    obtain ⟨_,_,_,_,_,_,b,_,e,rfl⟩ := x
    obtain ⟨_,_,_,_,_,_,g,_,k,rfl⟩ := y
    rw [b.traceEq g,ih e k]

variable {lft rgt : Report}

theorem ActiveRun.unique (x : ActiveRun c i s t lft)
    (y : ActiveRun c i s u rgt) : t = u := by
  obtain ⟨_,_,_,_,_,_,a,b,d,e,f,_⟩ := x
  obtain ⟨_,_,_,_,_,_,g,h,k,m,n,_⟩ := y
  cases segment_unique a g rfl
  cases b.unique h
  cases segment_unique d k rfl
  cases GSAnnounce.ARM64.unique e.ran m.ran
  exact segment_unique f n rfl

theorem Ending.unique (x : Ending c s t lft) (y : Ending c s u rgt) : t = u := by
  unfold Ending at x y
  cases hit : OnUnsubscribe.target c.a.q <;> rw [hit] at x y
  · exact x.1.trans y.1.symm
  · obtain ⟨_,a,b⟩ := x
    obtain ⟨_,d,e⟩ := y
    cases segment_unique a d rfl
    split at b <;> rename_i choice
    · rw [if_pos choice] at e
      exact b.unique e
    · rw [if_neg choice] at e
      exact b.1.trans e.1.symm

theorem Execution.unique (x : Execution c s lft t) (y : Execution c s rgt u) : t = u := by
  obtain ⟨_,_,_,a,b,d,e⟩ := x
  obtain ⟨_,_,_,f,g,h,k⟩ := y
  cases segment_unique a f rfl
  cases segment_unique b g rfl
  cases d.unique h
  exact segment_unique e k rfl

end Libp2p.OnUnsubscribe.ARM64
