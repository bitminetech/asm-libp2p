import Proofs.RpcSubRISCV64Removal
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem removeCall (e : Boundary c p s) (env : RemoveEnvironment c p s)
    (i : Nat) (hi : i < c.a.q.entries.length) (valid : MeshRemove.valid (c.a.q.membership i))
    (h : Held c p s t) (site : RemoveSite c (c.a.sub i) (c.a.topic i) t)
    (data : MeshRemove.Inputs (view p t).read64 (c.a.sub i) (c.a.topic i) c.a.now (c.a.state+920)
      (c.a.q.membership i)) :
    ∃ u es, LeaveRun c p i t u es ∧ At c p s u (c.base+840) ∧
      Untouched c.a (MeshRemove.update .riscv64 (c.a.q.membership i) Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) (view p t)) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have entry := env i hi valid t h.stable h.frame site data
  have r := e.geometry.layout hi
  obtain ⟨xs,ys,zs,u,run,ok⟩ := MeshRemove.RISCV64.checked entry
  have foot := MeshRemove.RISCV64.footprint entry ok.value
  have post := ok.value
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    subst y
    exact no (removeBytes r hy)
  have beyond : Beyond c (view p t) (view p u) := by
    intro x no
    exact asByte e (outside x no)
  have saved := Slots.keep e h.saved beyond
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have staged := afterRemoval e post
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)

  have st := ok.abi.1
  have stable : Stable p t u :=
    ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary,st.control⟩
  exact ⟨u,(xs,ys,zs),⟨entry,run⟩,⟨⟨chainStable h.stable stable,frame,saved⟩,
    ok.abi.2.1,ok.abi.2.2.1⟩,staged,beyond⟩

end Libp2p.RpcSub.RISCV64
