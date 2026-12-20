import Proofs.RpcPartialRISCV64Invoke0
import Models.RpcPartialRISCV64Reserve
import Proofs.ActionReserveRISCV64Equal
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem actionEnd {base stop : Address} {s t : Machine} {trace : List ShellEvent.RISCV64.Observation}
    (run : ShellEvent.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem extendAction (h : Stable p s t) (z : ShellEvent.RISCV64.Stable p t u)
    : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.memory,?_⟩
  · intro i hi fc ms
    have smaller : ShellEvent.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control



theorem fillView (e : Boundary c p s) (t : Machine) (v : Word) (i k : Nat) :
    view p (ShellEvent.fill (storeWord p) v i t k) =
      ShellEvent.fill Arm64.Memory.write64 v i (view p t) k := by
  induction k generalizing i t with
  | zero => rfl
  | succ k ih =>
    rw [ShellEvent.fill,ShellEvent.fill,ih,writeView e]

theorem takeSpace (e : Boundary c p s) (env : ActionEnvironment c p s)
    (h : Held c p s t) (site : ReserveSite c t) (f : Fields)
    (valid : ShellEvent.Valid (action c.a.q f))
    (header : Header c.a (view p t).read64)
    (size : (view p t).read64 (c.frame+472) = word (action c.a.q f).length)
    (kind : (view p t).read64 (c.frame+480) = 20) :
    ∃ u, ActionRun c p f t u ∧ At c p s u (c.base+616) ∧
      u.regs.get? .x10 = some (ShellEvent.status (action c.a.q f)) ∧
      Beyond c (view p t) (view p u) ∧
      (view p u) = ShellEvent.appendRecord Arm64.Memory.write64 c.a.actions (action c.a.q f) (view p t) := by
  have entry := env f t h.stable h.frame site valid header size kind
  obtain ⟨_,_,bound,uniq,_⟩ := ActionReserve.RISCV64.equal.termination p t c.reserve c.a.actions (c.frame+472) c.reserveRet (action c.a.q f) entry
  obtain ⟨v,rv,foot,_⟩ := ActionReserve.RISCV64.equal.memorySafety p t c.reserve c.a.actions (c.frame+472) c.reserveRet (action c.a.q f) entry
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
  refine ⟨u,⟨entry,site,run,bound⟩,⟨⟨extendAction h.stable fr,frame,h.saved.keep e unchanged⟩,actionEnd run,(fr.registers .x2 rfl).trans site.stack⟩,status,unchanged,?_⟩
  have post : u.mem = (ShellEvent.appendRecord (storeWord p) c.a.actions (action c.a.q f) t).mem := out
  rw [viewEq (p:=p) post]
  unfold ShellEvent.appendRecord
  split
  · simp only [fillView e,writeView e]
  · rfl

end Libp2p.RpcPartial.RISCV64
