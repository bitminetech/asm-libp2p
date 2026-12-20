import Proofs.YamuxFrameRISCV64Invoke1
import Models.YamuxFrameRISCV64Finish
import Proofs.MuxEndFrameRISCV64Equal
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem invokeFinish (e : Boundary c p s) {before : States c.a} (env : FinishEnvironment c p s before)
    (h : Held c p s t) (site : FinishFrameSite c t)
    (prev : before (project c.a (view p t)))
    (data : EndPacket c.a.q.finish c.frame (view p t)) :
    ∃ u, FinishRun c p t u ∧ At c p s u (c.base+792) ∧
      finishState c p c.a.q.finish before (project c.a (view p u)) := by
  obtain ⟨entry,inside⟩ := env t h.stable h.frame site prev data

  obtain ⟨u,run,sy,pc,sp,_,_,mem,foot,_⟩ := MuxEndFrame.RISCV64.verified entry
  obtain ⟨_,_,bound,_⟩ := MuxEndFrame.RISCV64.equal.termination _ _ _ entry
  have stable : Stable p s u := by
    refine ⟨?_,sy.tags.trans h.stable.tags,sy.effects.trans h.stable.effects,
      sy.cycles.trans h.stable.cycles,sy.choices.trans h.stable.choices,h.stable.ordinary.trans sy.ordinary,?_⟩
    · intro j hj fc ms
      exact (sy.registers j (by cases j <;> first | rfl | contradiction)).trans (h.stable.registers _ hj fc ms)
    · rw [sy.registers .fcsr rfl,sy.registers .mstatus rfl];exact h.stable.control
  have outside (x : Word) (hx : ¬(c.nested x ∨ c.a.writes x)) : u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    exact hx (eq.symm ▸ inside _ hy)
  have change (x : Word) (hx : ¬(c.nested x ∨ c.a.writes x)) : (view p u).read8 x = (view p t).read8 x :=
    asByte e (outside x hx)
  have frame : Same c p s u := fun x ord hx =>
    (outside x (fun g => hx (g.imp_left nestedStack))).trans (h.frame x ord hx)

  have unchanged : Beyond c (view p t) (view p u) := change
  refine ⟨u,⟨entry,site,data,run,bound⟩,⟨⟨stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,t,prev,site,data,?_⟩
  rw [viewEq (p:=p) mem]
  all_goals rfl

end Libp2p.YamuxFrame.RISCV64
