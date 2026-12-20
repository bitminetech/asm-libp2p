import Proofs.RpcSubRISCV64Compare
import Models.RpcSubRISCV64Notify
import Proofs.RpcSubRISCV64Byte
import Proofs.PeerTopicRISCV64Equal
import Proofs.RpcSubNotification
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem notifyCall (e : Boundary c p s) (env : NotifyEnvironment c p s)
    (h : Held c p s t) (site : NotifySite c t) (valid : PeerTopic.Valid (notification c.a.q f))
    (data : PeerTopic.Inputs (view p t).read64 c.a.actions (c.frame+176) (c.frame+48) (notification c.a.q f))
    (bytes : ∀ j < (notification c.a.q f).n, (view p t).read8 (c.frame+208+word j) =
      (notification c.a.q f).payload j) :
    ∃ u, NotifyRun c p f t u ∧ At c p s u (c.base+584) ∧
      u.regs.get? .x10 = some (PeerTopic.status (notification c.a.q f)) ∧
      (view p u) = PeerTopic.reference Arm64.Memory.write8 Arm64.Memory.write64 c.a.actions (notification c.a.q f) (view p t) := by
  have entry := env f valid t h.stable h.frame site data bytes
  obtain ⟨u,run,z,pc,status,raw⟩ := PeerTopic.RISCV64.verified entry
  have changed : (Same c p s) (PeerTopic.reference (PeerTopic.RISCV64.storeByte p) (PeerTopic.RISCV64.storeWord p) c.a.actions (notification c.a.q f) t) := by
    refine eventFrame _ _ _ valid ?_ ?_ _ h.frame

    · intro m hm x hx b y mapped away
      have ne : y ≠ x := fun eq => away (.inr (.inr (eq.symm ▸ hx)))
      simp [PeerTopic.RISCV64.storeByte,e.flat,VarintLength.RISCV64.patchByte,
        Std.ExtHashMap.getElem?_insert,BitVec.toNat_inj,ne,Ne.symm ne]
      exact hm _ mapped away
    · exact fun _ hm _ hx w => Same.store e hm (.inr (fun y hy => .inr (hx y hy))) w
  have frame : Same c p s u := by
    intro y mapped hy
    rw [raw]
    exact changed y mapped hy
  have memory : view p u = PeerTopic.reference Arm64.Memory.write8 Arm64.Memory.write64 c.a.actions (notification c.a.q f) (view p t) := by
    rw [viewEq raw]
    exact eventView (PeerTopic.RISCV64.storeByte p) (PeerTopic.RISCV64.storeWord p) (view p)
      (fun m x b => by rw [PeerTopic.RISCV64.storeByte,e.flat,writeByte e]) (writeView e) _
  have beyond : Beyond c (view p t) (view p u) := by
    rw [memory]
    exact fun x away => eventOutside valid c.a.actions _ x (fun k => away (.inr (.inr k)))
  have saved := Slots.keep e h.saved beyond
  have stable : Stable p s u := by
    refine ⟨?_,z.tags.trans h.stable.tags,z.effects.trans h.stable.effects,z.cycles.trans h.stable.cycles,
      z.choices.trans h.stable.choices,h.stable.ordinary.trans z.ordinary,?_⟩
    · intro i hi fc ms
      have smaller : PeerTopic.RISCV64.volatile i = false := by
        cases i <;> first | rfl | contradiction
      exact (z.registers _ smaller).trans (h.stable.registers _ hi fc ms)
    · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.stable.control

  exact ⟨u,⟨entry,site,run⟩,⟨⟨stable,frame,saved⟩,pc,(z.registers .x2 rfl).trans site.stack⟩,status,memory⟩

end Libp2p.RpcSub.RISCV64
