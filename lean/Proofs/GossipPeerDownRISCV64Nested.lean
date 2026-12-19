import Proofs.MeshRemoveRISCV64Equal
import Proofs.GossipPeerDownRISCV64Prepare
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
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




variable {cell topic k : Word} {row : Row}

def changed (c : Call) (x : Word) := c.nested.Contains x ∨ c.a.changes x

theorem changedOwned (x : Word) (h : changed c x) : c.owned x :=
  Or.imp Or.inr id h

theorem slotFrame (e : Boundary c p s) (h : Delta p (changed c) t u)
    (slots : Slots c p t cell topic k) : Slots c p u cell topic k := by
  have hf : 80 ≤ c.frame.toNat := by
    have := e.space
    unfold Call.frame
    bv_omega
  have keep (x : Word) (slot : c.localWord x) : loadWord p u x = loadWord p t x := by
    apply Delta.read e h changedOwned (canRead (.inl slot))
    rintro b ⟨j,hj,rfl⟩ hb
    have here := e.inFrame x slot j hj
    rcases hb with nested|⟨y,w,byte⟩
    · change c.frame.toNat ≤ _ ∧ _ at here
      change (c.frame-80).toNat ≤ _ ∧ _ < (c.frame-80).toNat + 80 at nested
      bv_omega
    · exact (e.independent _ (.inl here)).1 (e.geometry.withinState y (changeData w) _ byte)
  exact ⟨(keep (c.frame+56) (.inr (.inr (.inr (.inr (.inr rfl)))))).trans slots.link,
    (keep (c.frame+8) (.inl rfl)).trans slots.time,
    (keep (c.frame+16) (.inr (.inl rfl))).trans slots.cfg,
    (keep (c.frame+24) (.inr (.inr (.inl rfl)))).trans slots.left,
    (keep (c.frame+32) (.inr (.inr (.inr (.inl rfl))))).trans slots.cellAt,
    (keep (c.frame+40) (.inr (.inr (.inr (.inr (.inl rfl)))))).trans slots.topicAt⟩

theorem childStack (e : Boundary c p s) :
    ∀ x, (c.child cell topic row).stackBytes x → c.nested.Contains x := by
  intro x h
  have hf : 80 ≤ c.frame.toNat := by
    have := e.space
    unfold Call.frame
    bv_omega
  change (c.frame-80).toNat ≤ x.toNat ∧ x.toNat < (c.frame-80).toNat+80
  rcases h with h|h
  · change (c.frame-32).toNat ≤ x.toNat ∧ x.toNat < (c.frame-32).toNat+32 at h
    bv_omega
  · change (c.frame-32-48).toNat ≤ x.toNat ∧ x.toNat < (c.frame-32-48).toNat+48 at h
    bv_omega

theorem childOwned (e : Boundary c p s) (occ : c.a.atRow cell topic row) :
    ∀ x, (c.child cell topic row).owned x → changed c x := by
  rintro x (stack|⟨y,w,j,hj,rfl⟩|stack)
  · exact .inl (childStack (cell:=cell) (topic:=topic) (row:=row) e x (.inl stack))
  · have edit : rowWrite cell topic y := by
      change y = cell ∨ y = topic+288 ∨ y = cell+40 at w
      rcases w with rfl|rfl|rfl <;> simp [rowWrite]
    exact .inr ⟨y,Args.changing occ edit,j,hj,rfl⟩
  · exact .inl (childStack (cell:=cell) (topic:=topic) (row:=row) e x (.inr stack))

theorem childResult (e : Boundary c p s) (occ : c.a.atRow cell topic row)
    (entry : MeshRemove.RISCV64.Boundary (c.child cell topic row) p t)
    (value : MeshRemove.RISCV64.Value (c.child cell topic row) p t u) :
    Delta p (changed c) t u ∧
    agrees c.a (loadWord p u) (MeshRemove.update .riscv64 row.leave writeView cell topic (loadWord p t)) := by
  have frame : Delta p (c.child cell topic row).owned t u := MeshRemove.RISCV64.footprint entry value
  have stack : Delta p c.stackBytes (MeshRemove.RISCV64.result (c.child cell topic row) p t) u :=
    fun a ha => value.1 a (fun _ hx => ha _ (.inr (childStack e _ hx)))
  refine ⟨frame.widen (childOwned e occ),(keepData e stack).trans ?_⟩
  exact (writes e).apply occ .riscv64 (fun _ _ => rfl)

theorem childStable (h : Stable p s t) (d : MeshRemove.RISCV64.Stable p t u) : Stable p s u :=
  ⟨fun r hr fc ms => (d.registers r hr fc ms).trans (h.registers r hr fc ms),
   d.tags.trans h.tags,d.effects.trans h.effects,d.cycles.trans h.cycles,d.choices.trans h.choices,
   h.ordinary.trans d.ordinary,MeshRemove.RISCV64.keepAcross h.control d.control,
   fun i => d.initialized (h.initialized i)⟩

end Libp2p.GossipPeerDown.RISCV64
