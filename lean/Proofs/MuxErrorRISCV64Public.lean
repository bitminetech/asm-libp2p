import Proofs.MuxErrorRISCV64Unique
import Requirements.MuxErrorRISCV64Pairs
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Machine}

theorem Execution.pair {a b : Report} (x : Execution c p s a t) (y : Execution c p f b g) :
    SameTrace c p a b := by
  obtain ⟨_,_,_,l,_⟩ := x
  obtain ⟨_,_,_,m,_⟩ := y
  exact l.ran.pair m.ran

theorem publicTrace : PublicTraceClaim := by
  intro c p s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.MuxError.RISCV64
