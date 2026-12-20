import Proofs.MplexFrameX86_64Setup
import Requirements.MplexFrameX86_64Execution
import Proofs.MplexFrameX86_64Dispatch

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def Runs (rights : Rights) (c : Call) (s : Cpu) (ks : List Stage) (u : Cpu) :=
  ∃ xs, Path rights c s ks xs u

variable {ks ls : List Stage} {xs : Report}

theorem Runs.join (a : Runs rights c s ks t) (b : Runs rights c t ls u) :
    Runs rights c s (ks ++ ls) u := by
  obtain ⟨xs,h⟩ := a
  induction h with
  | done => exact b
  | next p _ ih =>
    obtain ⟨ys,h⟩ := ih b
    exact ⟨_,.next p h⟩

theorem Runs.code {ev : List Observation} (h : Segment rights c.base s ev u) :
    Runs rights c s [.code ev] u := ⟨_,.next ⟨rfl,h⟩ (.done _)⟩

theorem savedField (e : Boundary rights c s) (m : Arm64.Memory) (v : Word) (j k : Nat)
    (fit : j = 1464 ∨ j = 1472 ∨ j = 1480)
    (loc : c.localWord (c.frame+word k)) :
    (m.write64 (c.a.connection+word j) v).read64 (c.frame+word k) = m.read64 (c.frame+word k) :=
  (keepStore _ _ (fun y hx hy => e.stackApart y (e.slot _ loc y hy)
    (Args.writesData (Args.edit e.geometry (.field fit) hx)))).whole


end Libp2p.MplexFrame.X86_64
