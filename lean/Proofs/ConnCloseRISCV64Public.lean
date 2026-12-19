import Proofs.ConnCloseRISCV64Unique
import Requirements.ConnCloseRISCV64Pairs
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Machine}

theorem HandleRun.pair (x : HandleRun c p s t) (y : HandleRun c p f g) :
    HandlePair c (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem SendRun.pair (x : SendRun c p s t) (y : SendRun c p f g) :
    SendPair c (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem Execution.pair {a b : Report} (x : Execution c p s a t) (y : Execution c p f b g) :
    SameTrace c p a b := by
  obtain ⟨_,_,_,l,_⟩ := x
  obtain ⟨_,_,_,m,_⟩ := y
  unfold RouteRun at l m
  by_cases live : active c.a.q
  · rw [if_pos live] at l m
    obtain ⟨i,rfl,_,d,_,h,_,z,eq⟩ := l
    obtain ⟨j,rfl,_,d',_,h',_,z',eq'⟩ := m
    rw [← eq] at z
    rw [← eq'] at z'
    exact ⟨d.ran.pair d'.ran,h.pair h',z.pair z'⟩
  rw [if_neg live] at l m
  rw [l.1,m.1]
  exact trivial

theorem publicTrace : PublicTraceClaim := by
  intro c p s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.ConnClose.RISCV64
