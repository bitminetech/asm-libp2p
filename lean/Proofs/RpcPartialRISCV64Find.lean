import Proofs.RpcPartialRISCV64Invoke0
import Models.RpcPartialRISCV64Find
import Proofs.TopicFindRISCV64Equal
import Proofs.RpcPartialBytes
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem findCall (e : Boundary c p s) (env : FindEnvironment c p s)
    (h : Held c p s t) (site : FindSite c t) (f : Fields) (valid : TopicFind.Valid (query c.a.q f))
    (data : TopicFind.DataAt (view p t).read64 (view p t).read8 c.a.state (c.frame+192) (query c.a.q f)) :
    ∃ u, FindRun c p f t u ∧ At c p s u (c.base+436) ∧
      (view p u) = (view p t).write64 (c.frame+464) (index c.a.q f) := by
  have entry := env f valid t h.stable h.frame site data

  obtain ⟨u,run,z,_,memory⟩ := TopicFind.RISCV64.call entry
  have pc : u.regs.get? .PC = some c.findRet := by
    have ends {base stop : Address} {s t : Machine} {trace : List TopicFind.RISCV64.Observation}
        (r : TopicFind.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
      induction r with
      | done _ returned => exact returned
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have raw : u.mem = (storeWord p t (c.frame+464) (index c.a.q f)).mem := memory
  have frame : Same c p s u := by
    intro a ordinary outside
    rw [raw]
    exact Same.store e h.frame (.inl ⟨464,by decide,by decide,by decide,rfl⟩) _ a ordinary outside
  have mem : view p u = (view p t).write64 (c.frame+464) (index c.a.q f) := by
    rw [viewEq raw,writeView e]
  have stable : Stable p s u := by
    refine ⟨?_,z.tags.trans h.stable.tags,z.effects.trans h.stable.effects,z.cycles.trans h.stable.cycles,
      z.choices.trans h.stable.choices,h.stable.ordinary.trans z.memory,?_⟩
    · intro i hi fc ms
      have smaller : TopicFind.RISCV64.volatile i = false := by
        cases i <;> first | rfl | contradiction
      exact (z.registers _ smaller).trans (h.stable.registers _ hi fc ms)
    · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.stable.control
  refine ⟨u,⟨entry,site,run.serial⟩,⟨⟨stable,frame,?_⟩,pc,
    (z.registers .x2 rfl).trans site.stack⟩,mem⟩
  rw [mem]
  exact h.saved.scratch e 464 (by decide) (by decide) (by decide) _

end Libp2p.RpcPartial.RISCV64
