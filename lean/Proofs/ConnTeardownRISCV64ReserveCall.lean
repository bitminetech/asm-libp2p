import Proofs.ConnTeardownRISCV64Invoke1
import Proofs.ActionReserveRISCV64Equal
import Models.ConnTeardownRISCV64Reserve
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

theorem actionEnd {base stop : Address} {s t : Machine} {trace : List ShellEvent.RISCV64.Observation}
    (run : ShellEvent.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem extend (h : Stable p s t) (z : ShellEvent.RISCV64.Stable p t u)
    : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.memory,?_⟩
  · intro i hi fc ms
    have smaller : ShellEvent.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control


theorem takeSpace (e : Boundary c p s) (env : ActionEnvironment c p s before)
    (h : Held c p s t) (site : ReserveSite c t)
    (prev : marked c before (project c.a (view p t)))
    (size : (view p t).read64 (c.frame+64) = 32)
    (kind : (view p t).read64 (c.frame+72) = 9) :
    ∃ u, ActionRun c p t u ∧ At c p s u (c.base+720) ∧
      u.regs.get? .x10 = some (ShellEvent.status (reservation c.a.q)) ∧
      reservedState c.a (reservation c.a.q) (marked c before) (project c.a (view p u)) := by
  have entry := env.entry t h.stable h.frame site prev e.geometry.action (env.header _ prev) size kind
  obtain ⟨_,_,bound,uniq,_⟩ := ActionReserve.RISCV64.equal.termination p t c.reserve c.a.actions (c.frame+64) c.reserveRet (reservation c.a.q) entry
  obtain ⟨v,rv,foot,_⟩ := ActionReserve.RISCV64.equal.memorySafety p t c.reserve c.a.actions (c.frame+64) c.reserveRet (reservation c.a.q) entry
  obtain ⟨u,path,fr,status,out⟩ := ShellEvent.RISCV64.call entry
  have run := path.serial
  have vu := (uniq _ _ rv).1.trans (uniq _ _ run).1.symm
  subst v
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro j hj eq
    rw [e.flat] at eq
    exact no (.inr (.inr ⟨j,hj,eq⟩))
  have unchanged : Beyond c (view p t) (view p u) := by
    intro x no
    exact asByte e (outside x no)
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨extend h.stable fr,frame,h.saved.keep e unchanged⟩,actionEnd run,(fr.registers .x2 rfl).trans site.stack⟩,status,?_⟩
  have post : u.mem = (ShellEvent.appendRecord (storeWord p) c.a.actions (reservation c.a.q) t).mem := out
  rw [viewEq (p:=p) post]
  unfold reservedState ActionReserve.appendRecord ShellEvent.appendRecord
  split
  · simp only [reservation,ShellEvent.fill,writeView e]
    exact ⟨_,⟨_,⟨_,⟨_,⟨_,prev,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  · exact prev

end Libp2p.ConnTeardown.RISCV64
