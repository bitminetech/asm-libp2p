import Proofs.GSAnnounceRISCV64Equal
import Proofs.OnUnsubscribeRISCV64Shield
import Proofs.OnUnsubscribeRISCV64Sending
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem announceCall (e : Boundary c p s) (env : Environment c p s)
    (h : Sending c p s t i) (yes : active c.a.q i) :
    ∃ u es, AnnounceRun c p i t u es ∧ AnnounceDone c p s u i := by
  have ann := e.geometry.announce i yes
  have data : GSAnnounce.Header (view p t).read64 (c.frame+56) c.a.q.announce := by
    unfold GSAnnounce.Header
    rw [ann.start,ann.count,ann.topic,ann.subscribe]
    simp only [BitVec.add_assoc]
    exact ⟨h.rack.first,h.rack.total,h.rack.offset,h.rack.zero80,h.rack.zero88,h.rack.zero96⟩
  obtain ⟨entry,inside⟩ := env.announce i yes t h.stable h.frame
    h.site h.prior ann.valid data
  obtain ⟨u,run,st,pc,sp,_,_,post,foot,_⟩ := GSAnnounce.RISCV64.verified entry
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
  have prior : published c p s i (project c.a (view p u)) := by
    refine ⟨t,h.prior,h.site,data,?_⟩
    exact congrArg (project c.a) (viewEq (p:=p) post).symm
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)
  have stable : Stable p t u := by
    refine ⟨fun r hv _ _ => st.registers r hv,st.tags,st.effects,st.cycles,st.choices,st.ordinary,?_⟩
    rw [st.registers .fcsr rfl,st.registers .mstatus rfl]
    exact .same _ _
  exact ⟨u,_,⟨entry,h.site,run,rfl⟩,
    ⟨⟨⟨chainStable h.stable stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,h.rack.keep e unchanged,prior⟩⟩

end Libp2p.OnUnsubscribe.RISCV64
