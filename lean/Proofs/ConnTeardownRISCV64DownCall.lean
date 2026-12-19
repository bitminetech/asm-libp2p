import Proofs.ConnTeardownRISCV64Invoke1
import Proofs.PeerDownRISCV64Equal
import Models.ConnTeardownRISCV64Depart
import Proofs.ConnTeardownTrail
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem invokeDown (e : Boundary c p s) (env : DepartEnvironment c p s before)
    (h : Held c p s t) (site : DepartSite c t) (prev : before (project c.a (view p t)))
    (data : PeerDown.Inputs (c.a.departure (c.frame+64)) (view p t).read64) :
    ∃ u, DepartRun c p t u ∧ At c p s u (c.base+652) ∧
      downState c p c.a.q.down before (project c.a (view p u)) := by
  obtain ⟨entry,inside⟩ := env.entry t h.stable h.frame site prev data
  obtain ⟨xs,plan,d,u,run,value,abi,foot,nested,bnd,_⟩ := PeerDown.RISCV64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    subst y
    exact no (inside x hy)
  have unchanged : Beyond c (view p t) (view p u) := by
    intro x no
    exact asByte e (outside x no)
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)
  obtain ⟨st,pc,sp,_⟩ := abi
  have stable : Stable p t u := ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary,st.control⟩
  exact ⟨u,⟨entry,site,xs,plan,d,run,nested,bnd⟩,⟨⟨chainStable h.stable stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,t,d,u,prev,site,data,value,rfl⟩

end Libp2p.ConnTeardown.RISCV64
