import Proofs.MplexFrameRISCV64Unique
import Requirements.MplexFrameRISCV64Pairs
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Machine}

theorem Piece.pair {k : Stage} {a b : Nested}
    (x : Piece c p s t a k) (y : Piece c p f g b k) :
    Pair c p (s,t,a) (f,g,b) k := by
  cases k with
  | code => exact ⟨x.2,y.2⟩
  | fail =>
    obtain ⟨a',ha,one⟩ := x
    obtain ⟨b',hb,two⟩ := y
    exact ⟨a',b',ha,hb,one.ran.pair two.ran⟩
  | find => exact ⟨_,x.2.ran,y.2.ran⟩
  | resolve => exact ⟨_,x.2.ran,y.2.ran⟩
  | reset => exact ⟨_,x.2.ran,y.2.ran⟩
  | create => exact ⟨x.2.ran,y.2.ran⟩
  | closeFrame => exact ⟨x.2.ran,y.2.ran⟩

theorem Path.pair {ks : List Stage} {a b : Report}
    (x : Path c p s ks a t) (y : Path c p f ks b g) : Pairs c p ks a b := by
  induction x generalizing f g b with
  | done => cases y;exact True.intro
  | next p _ ih =>
    cases y with
    | next q rest => exact ⟨p.pair q,ih rest⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t a b
  obtain ⟨xs,u,left,_⟩ := verified a
  obtain ⟨ys,v,right,_⟩ := verified b
  exact ⟨xs,ys,u,v,left,right,Path.pair left right⟩

end Libp2p.MplexFrame.RISCV64
