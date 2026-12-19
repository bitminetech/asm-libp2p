import Proofs.QDialFailedRISCV64Unique
import Requirements.QDialFailedRISCV64Pairs
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Machine}

theorem SearchRun.pair (x : SearchRun c p s t) (y : SearchRun c p f g) :
    SearchPair c p (s,t) (f,g) := by
  have pub : Conn.RISCV64.PublicTraceClaim := Conn.RISCV64.equal.publicTrace
  have hx : loadWord p s c.a.input = c.a.q.lookup.handle := x.input.handle
  have hy : loadWord p f c.a.input = c.a.q.lookup.handle := y.input.handle
  refine (pub _ _ _ _ _ x.entry y.entry  (by
    simp only [Slot.RISCV64.Call.header,Slot.RISCV64.Call.handle,Slot.RISCV64.Call.headerAt,Slot.RISCV64.word,Conn.RISCV64.leafCall,Call.lookup,x.site.request,y.site.request]
    exact hx.trans hy.symm) ?_).choose_spec.choose_spec.2.2
  simp only [Slot.RISCV64.Call.header,Slot.RISCV64.Call.handle,Slot.RISCV64.Call.headerAt,Slot.RISCV64.word,Conn.RISCV64.leafCall,Call.lookup]
  change Slot.low32 (loadWord p s c.a.input) < Slot.countWord (Conn.slotTable c.a.q.lookup.geometry) → loadWord p s (c.a.state + Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) (loadWord p s c.a.input)) = loadWord p f (c.a.state + Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) (loadWord p f c.a.input))
  rw [hx,hy]
  intro fit
  exact (x.input.candidate fit).trans (y.input.candidate fit).symm

theorem ReleaseRun.pair (x : ReleaseRun c p s t) (y : ReleaseRun c p f g) :
    ReleasePair c p (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem ReasonRun.pair (x : ReasonRun c p s t) (y : ReasonRun c p f g) :
    ReasonPair c p (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem PhaseRun.pair {a b : Option Nested} (x : PhaseRun c p s a t) (y : PhaseRun c p f b g) :
    PhasePair c p a b := by
  obtain ⟨_,_,_,_,_,_,_,l,_,r,rfl⟩ := x
  obtain ⟨_,_,_,_,_,_,_,m,_,q,rfl⟩ := y
  exact ⟨l.pair m,r.ran.pair q.ran⟩

theorem Execution.pair {a b : Report} (x : Execution c p s a t) (y : Execution c p f b g) :
    SameTrace c p a b := by
  obtain ⟨_,_,_,l,_,r,_⟩ := x
  obtain ⟨_,_,_,m,_,q,_⟩ := y
  refine ⟨l.pair m,?_⟩
  unfold RouteRun at r q
  split at r <;> rename_i h
  · rw [if_pos h] at q
    rw [r.2.1,q.2.1,r.2.2,q.2.2]
    exact ⟨trivial,trivial⟩
  · rw [if_neg h] at q
    split at r <;> rename_i h'
    · rw [if_pos h'] at q
      rw [r.2.1,q.2.1,r.2.2,q.2.2]
      exact ⟨trivial,trivial⟩
    rw [if_neg h'] at q
    obtain ⟨_,_,p,_,d,eq⟩ := r
    obtain ⟨_,_,p',_,d',eq'⟩ := q
    rw [eq,eq']
    exact ⟨p.pair p',d.pair d'⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.QDialFailed.RISCV64
