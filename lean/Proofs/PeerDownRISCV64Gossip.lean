import Proofs.GossipPeerDownRISCV64Equal
import Proofs.PeerDownRISCV64Slots
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




def early (c : Call) (x : Word) := c.stackBytes x ∨ c.a.child.changes x
theorem earlyOwned (x : Word) (h : early c x) : c.owned x :=
  Or.imp id Or.inl h

def changed (c : Call) (x : Word) := c.nested.Contains x ∨ c.a.child.changes x

theorem changedOwned (x : Word) (h : changed c x) : c.owned x :=
  Or.imp Or.inr Or.inl h

theorem slotFrame (e : Boundary c p s) (h : Delta p (changed c) t u)
    (slots : Slots c p t) : Slots c p u := by
  have hf : 144 ≤ c.frame.toNat := by
    have := e.space
    unfold Call.frame
    bv_omega
  have keep (x : Word) (slot : c.localWord x) : loadWord p u x = loadWord p t x := by
    apply Delta.read e h changedOwned (canRead (.inl slot))
    rintro b ⟨j,hj,rfl⟩ hb
    have here := e.inFrame x slot j hj
    rcases hb with nested|⟨y,w,byte⟩
    · change c.frame.toNat ≤ _ ∧ _ at here
      change (c.frame-144).toNat ≤ _ ∧ _ < (c.frame-144).toNat + 144 at nested
      bv_omega
    · exact (e.independent _ (.inl here)).1 (e.geometry.gossip.withinState y (GossipPeerDown.changeData w) _ byte)
  exact ⟨(keep (c.frame+88) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))).trans slots.link,
    (keep (c.frame+48) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))).trans slots.state,
    (keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).trans slots.request,
    (keep (c.frame+64) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))).trans slots.actions,
    (keep (c.frame+72) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))).trans slots.peer⟩

theorem childStack (e : Boundary c p s) :
    ∀ x, c.gossip.stackBytes x → c.nested.Contains x := by
  intro x h
  have hf : 144 ≤ c.frame.toNat := by
    have := e.space
    unfold Call.frame
    bv_omega
  change (c.frame-144).toNat ≤ x.toNat ∧ x.toNat < (c.frame-144).toNat+144
  rcases h with h|h
  · change (c.frame-64).toNat ≤ x.toNat ∧ x.toNat < (c.frame-64).toNat+64 at h
    bv_omega
  · change (c.frame-64-80).toNat ≤ x.toNat ∧ x.toNat < (c.frame-64-80).toNat+80 at h
    bv_omega


theorem childStable (h : Stable p s t) (d : GossipPeerDown.RISCV64.Stable p t u) : Stable p s u :=
  ⟨fun r hr fc ms => (d.registers r hr fc ms).trans (h.registers r hr fc ms),
   d.tags.trans h.tags,d.effects.trans h.effects,d.cycles.trans h.cycles,d.choices.trans h.choices,
   h.ordinary.trans d.ordinary,MeshRemove.RISCV64.keepAcross h.control d.control⟩

theorem resume (e : Boundary c p s) (h : Entered c p s t) (mem : t.mem = (spills c p s).mem)
    (abi : GossipPeerDown.RISCV64.ABI c.gossip p t u)
    (sameMem : GossipPeerDown.RISCV64.Unchanged c.gossip p t u) :
    Live c p s u 9 ∧ u.regs.get? .x2 = some c.frame ∧ Delta p (early c) s u ∧ Slots c p u := by
  have inc : ∀ x, c.gossip.owned x → changed c x := fun x => Or.imp (childStack e x) id
  have child : Delta p (changed c) t u := Delta.widen (P:=c.gossip.owned) sameMem inc
  have d := ((spillDelta e mem).widen (Q:=early c) (fun _ => Or.inl)).chain child
    (fun _ => Or.imp Or.inr id)
  exact ⟨⟨childStable h.stable abi.1,keepImage e d earlyOwned,abi.2.1⟩,abi.2.2.1,d,
    slotFrame e child (initial e mem)⟩

end Libp2p.PeerDown.RISCV64
