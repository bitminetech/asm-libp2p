import Proofs.RpcPartialRISCV64Invoke0
import Models.RpcPartialRISCV64Digest
import Proofs.HashRISCV64Equal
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

theorem digestCall (e : Boundary c p s) (env : DigestEnvironment c p s)
    (h : Held c p s t) (site : DigestSite c t) (bs : List UInt8) (lim : bs.length ≤ 256)
    (size : (view p t).read64 (c.frame+192) = word bs.length)
    (data : ∀ j < bs.length, (view p t).read8 (c.frame+208+word j) = (bs[j]?.getD 0).toBitVec) :
    ∃ u, DigestRun c p bs t u ∧ At c p s u (c.base+420) ∧
      (view p u) = (view p t).write64 (c.frame+200) (Hash.digest bs) := by
  have entry := env bs lim t h.stable h.frame site size data
  obtain ⟨u,run,post⟩ := Hash.RISCV64.closed_refinement entry.boundary entry.loaded
  have raw : u.mem = (storeWord p t (c.frame+200) (Hash.digest bs)).mem := post.memory
  have frame : Same c p s u := by
    intro a ordinary outside
    rw [raw]
    exact Same.store e h.frame (.inl ⟨200,by decide,by decide,by decide,rfl⟩) _ a ordinary outside
  have mem : view p u = (view p t).write64 (c.frame+200) (Hash.digest bs) := by
    rw [viewEq raw,writeView e]
  have z := post.stable.1
  have stable : Stable p s u := by
    refine ⟨?_,z.tags.trans h.stable.tags,z.effects.trans h.stable.effects,z.cycles.trans h.stable.cycles,
      z.choices.trans h.stable.choices,h.stable.ordinary.trans post.stable.2,?_⟩
    · intro i hi fc ms
      have smaller : Hash.RISCV64.volatile i = false := by
        cases i <;> first | rfl | contradiction
      exact (z.registers _ smaller).trans (h.stable.registers _ hi fc ms)
    · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.stable.control
  refine ⟨u,⟨entry,site,run.serial⟩,⟨⟨stable,frame,?_⟩,post.returned,
    (z.registers .x2 rfl).trans site.stack⟩,mem⟩
  rw [mem]
  exact h.saved.scratch e 200 (by decide) (by decide) (by decide) _

end Libp2p.RpcPartial.RISCV64
