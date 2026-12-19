import Proofs.CtlPruneRISCV64Removal
import Models.CtlPruneRISCV64Leave
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem removeCall (e : Boundary c p s) (h : Removing c p s t pos i)
    (found : CtlPrune.target c.a.q = some i) (active : joined (c.a.q.row i)) :
    ∃ u es, LeaveRun c p i t u es ∧ Waiting c p s u pos i := by
  have hi := targetBound _ found
  have data := h.fresh.records i hi
  rw [← show loadWord p t = (view p t).read64 from funext (readView _ _)] at data
  have entry := e.removeEnvironment i found t h.stable h.frame h.pc h.stack h.link
    h.cell h.topic h.clock h.scoring ⟨active,e.geometry.consistent i hi active⟩ data
  obtain ⟨xs,ys,zs,u,run,ok⟩ := MeshRemove.RISCV64.checked entry
  have foot := MeshRemove.RISCV64.footprint entry ok.value
  have post := ok.value
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    subst y
    exact no (removeBytes found active hy)
  have saved : Slots c s (view p u) pos (fields c.a.q) (c.a.cell i) := by
    apply h.saved.keep
    intro x k y hy
    have eq := outside y (shield e k hy)
    exact asByte e eq
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have staged := afterRemoval e h found active post
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)
  exact ⟨u,(xs,ys,zs),⟨entry,run⟩,⟨⟨⟨chainStable h.stable ok.abi.1,frame,saved⟩,
    ok.abi.2.1,ok.abi.2.2.1⟩,staged⟩⟩

end Libp2p.CtlPrune.RISCV64
