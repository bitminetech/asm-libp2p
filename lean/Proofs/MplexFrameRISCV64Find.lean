import Proofs.MplexFrameRISCV64Setup
import Models.MplexFrameRISCV64Find
import Proofs.MuxFindRISCV64Equal
import Proofs.MuxFindRISCV64Call
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem searchEnd {base stop : Address} {s t : Machine} {trace : List MuxFind.RISCV64.Observation}
    (run : MuxFind.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem extendFind (h : Stable p s t) (z : MuxFind.RISCV64.Stable p t u)
    : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.memory,?_⟩
  · intro i hi fc ms
    have smaller : MuxFind.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control



theorem invokeFind (e : Boundary c p s) (env : FindEnvironment c p s)
    (h : Held c p s t) (site : FindSite c t)
    (prev : preparedState c.a (view p s) (project c.a (view p t)))
    (data : QueryData c.a c.frame (view p t)) :
    ∃ u, FindRun c p t u ∧ At c p s u (c.base+144) ∧
      (view p u) = (view p t).write64 (c.frame+88) (lookup c.a.q) := by
  have entry := env t h.stable h.frame site prev data

  obtain ⟨u,run,stable,_,mem⟩ := MuxFind.RISCV64.call entry
  obtain ⟨_,_,bound,_⟩ := MuxFind.RISCV64.equal.termination _ _ _ _ _ _ _ _ entry
  have raw : u.mem = (storeWord p t (c.frame+88) (lookup c.a.q)).mem := mem
  have frame : Same c p s u := by
    intro x ord outside
    rw [raw]
    exact Same.store e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _ x ord outside
  have post := (viewEq (p:=p) raw).trans (writeView e _ _ _)
  refine ⟨u,⟨entry,site,data,run.serial,bound⟩,⟨⟨extendFind h.stable stable,frame,?_⟩,searchEnd run.serial,
    (stable.registers .x2 rfl).trans site.stack⟩,post⟩
  rw [post]
  exact Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) _


end Libp2p.MplexFrame.RISCV64
