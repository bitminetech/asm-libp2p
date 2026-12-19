import Proofs.OnDisconnectRISCV64Invoke0
import Proofs.PeerOtherRISCV64Equal
import Models.OnDisconnectRISCV64Other
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a} {r : Round}

theorem searchEnd {base stop : Address} {s t : Machine} {trace : List PeerOther.RISCV64.Observation}
    (run : PeerOther.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

theorem extendPeer (h : Stable p s t) (z : PeerOther.RISCV64.Stable p t u)
    : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.memory,?_⟩
  · intro i hi fc ms
    have smaller : PeerOther.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control


theorem findOther (e : Boundary c p s) (env : OtherEnvironment c p s before r)
    (h : Held c p s t) (site : OtherSite c t)
    (prev : before (project c.a (view p t)))
    (peer : (view p t).read64 (c.frame+64) = index c.a.q)
    (exclude : (view p t).read64 (c.frame+72) = word (first c.a.q)) :
    ∃ u, OtherRun c p r t u ∧ At c p s u (c.base+116) ∧
      (view p u) = (view p t).write64 (c.frame+80) (word (other c.a.q r)) := by
  have entry := env.entry t h.stable h.frame site prev peer exclude
  obtain ⟨u,run,stable,_,mem⟩ := PeerOther.RISCV64.call entry.native entry.records entry.excludedSlot
  obtain ⟨_,_,bound,_⟩ := PeerOther.RISCV64.equal.termination _ _ _ _ _ _ _ _ _ _ _ entry
  have key : mappedBytes (p.view t) (c.frame+64) 8 = index c.a.q := (readView _ _ _).trans peer
  rw [key] at mem
  have raw : u.mem = (storeWord p t (c.frame+80) (word (other c.a.q r))).mem := mem
  have frame : Same c p s u := by
    intro x ord outside
    rw [raw]
    exact Same.store e h.frame (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _ x ord outside
  have post := (viewEq (p:=p) raw).trans (writeView e _ _ _)
  refine ⟨u,⟨entry,site,peer,run.serial,bound⟩,⟨⟨extendPeer h.stable stable,frame,?_⟩,searchEnd run.serial,
    (stable.registers .x2 rfl).trans site.stack⟩,post⟩
  rw [post]
  exact Slots.scratch e h.saved 80 (by decide) (by decide) (by decide) _

end Libp2p.OnDisconnect.RISCV64
