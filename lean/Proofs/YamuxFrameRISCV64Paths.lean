import Proofs.YamuxFrameRISCV64Shield
import Requirements.YamuxFrameRISCV64Execution
import Proofs.YamuxFrameRISCV64Dispatch
import Proofs.YamuxFramePreserve
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem protectData (e : Boundary c p s) (h : Untouched c.a m n) {a : Word} (w : c.a.readWord a) :
    n.read64 a = m.read64 a :=
  Unchanged.whole (fun x hx => h x (Args.readable e.geometry w hx))

theorem placeData (e : Boundary c p s) (m : Arm64.Memory) {a : Word} (w : c.localWord a) (v : Word) :
    Untouched c.a m (m.write64 a v) := by
  intro x hx
  exact Except.store _ _ _ _ (fun hy => e.stackApart x (e.slot _ w x hy) hx)



def Runs (c : Call) (p : Mapping) (s : Machine) (ks : List Stage) (u : Machine) :=
  ∃ xs, Path c p s ks xs u

variable {ks ls : List Stage} {xs : Report}

theorem Runs.join (a : Runs c p s ks t) (b : Runs c p t ls u) :
    Runs c p s (ks ++ ls) u := by
  obtain ⟨xs,h⟩ := a
  induction h with
  | done => exact b
  | next p _ ih =>
    obtain ⟨ys,h⟩ := ih b
    exact ⟨_,.next p h⟩

theorem Runs.code {ev : List Observation} (h : Segment c.base c.caller s ev u) :
    Runs c p s [.code ev] u := ⟨_,.next ⟨rfl,h⟩ (.done _)⟩

theorem savedField (e : Boundary c p s) (m : Arm64.Memory) (v : Word) (j k : Nat)
    (fit : j = 1464 ∨ j = 1472 ∨ j = 1480 ∨ j = 1496 ∨ j = 1504 ∨ j = 1512)
    (loc : c.localWord (c.frame+word k)) :
    (m.write64 (c.a.connection+word j) v).read64 (c.frame+word k) = m.read64 (c.frame+word k) :=
  (keepStore _ _ (fun y hx hy => e.stackApart y (e.slot _ loc y hy)
    (Args.writesData (Args.edit e.geometry (.field fit) hx)))).whole


end Libp2p.YamuxFrame.RISCV64
