import Proofs.OnSentRISCV64Control

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

theorem outside_patch (e : Entry c p s) (m : Machine) (v : Address) (k : Fin 8) :
    Outside p m (patchWord m (p.physical (c.stackWord (8 * k.val))) v) [c.frame] := by
  have old := VarintPut.RISCV64.Frame.refl p c.frame m
  have cont := e.contiguous _ (slot_permitted c p s k)
  exact Outside.ofWriter (old.patchWord _ v (frameWordSpan e.frameValid ⟨k,rfl⟩) cont
    (fun j hj => (cont j hj).symm ▸ e.ordinary _ (slot_permitted c p s k) j hj)) (by simp)

structure Saved (c : Call) (p : Mapping) (s t : Machine) : Prop where
  outside : Outside p s t [c.frame]
  sp : t.regs.get? .x2 = some (c.stackWord 32)
  node : mappedBytes (p.view t) (c.stackWord 32) 8 = c.node
  input : mappedBytes (p.view t) (c.stackWord 40) 8 = c.input
  link : mappedBytes (p.view t) (c.stackWord 56) 8 = c.returnPC

theorem Saved.transfer (h : Saved c p s t) (mem : u.mem = t.mem)
    (sp : u.regs.get? .x2 = t.regs.get? .x2) : Saved c p s u := by
  have v : p.view u = p.view t := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, mem]
  refine ⟨h.outside.trans (Outside.same mem), sp.trans h.sp, ?_, ?_, ?_⟩ <;> rw [v]
  · exact h.node
  · exact h.input
  · exact h.link

theorem Saved.register (h : Saved c p s t) {r : Register} (v : RegisterType r) (apart : .x2 ≠ r) :
    Saved c p s (advanceRegister c.base i t r v) :=
  h.transfer rfl (unchanged _ (by decide) (by decide) apart)

theorem Saved.flow (h : Saved c p s t) (edge : Flow c p s t u i j) : Saved c p s u :=
  h.transfer edge.mem (edge.regs .x2 (by decide) (by decide))

theorem savedCall (b : Entry c p s) (call : CallReady c p s t)
    (sp : u.regs.get? .x2 = some c.lookup.stack)
    (frame : Outside p t u [c.lookup.frame,c.lookup.out]) : Saved c p s u := by
  let z := patchWord s (p.physical (c.stackWord 56)) c.returnPC
  let n := patchWord z (p.physical (c.stackWord 32)) c.node
  let d := patchWord n (p.physical (c.stackWord 40)) c.input
  have same : p.view t = p.view d := by
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view, show t.mem = d.mem from call.memory]
  have outer : Outside p t u [c.frame] := by
    intro a far
    apply frame
    intro reg member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rintro ⟨v, inside, conflict⟩
    apply far c.frame (by simp)
    refine ⟨v, ?_, conflict⟩
    rcases member with rfl | rfl
    · exact nestedFrameContains inside
    · exact resultContains b inside
  have kept (m : Machine) (v : Address) (k l : Fin 8) (h : k ≠ l) :=
    mapped_outside_word p m _ v _ (slotsApart b h)
  refine ⟨(outside_patch b s c.returnPC 7).trans ((outside_patch b z c.node 4).trans
    ((outside_patch b n c.input 5).trans ((Outside.same call.memory).trans outer))), ?_, ?_, ?_, ?_⟩
  · exact sp.trans (congrArg some (frame_address c))
  · refine (nestedSaved b frame 4 (by decide) (by decide)).trans ?_
    rw [same]
    exact (kept n c.input 4 5 (by decide)).trans
      (mapped_saved_word p z _ _ (b.contiguous _ (slot_permitted c p s 4)))
  · refine (nestedSaved b frame 5 (by decide) (by decide)).trans ?_
    rw [same]
    exact mapped_saved_word p n _ _ (b.contiguous _ (slot_permitted c p s 5))
  · refine (nestedSaved b frame 7 (by decide) (by decide)).trans ?_
    rw [same]
    exact (kept n c.input 7 5 (by decide)).trans ((kept z c.node 7 4 (by decide)).trans
      (mapped_saved_word p s _ _ (b.contiguous _ (slot_permitted c p s 7))))

theorem Saved.read (h : Saved c p s t) {reg : Region} (apart : physicalApart p c.frame reg)
    {addr : Address} (inside : Span reg addr 8) :
    mappedBytes (p.view t) addr 8 = mappedBytes (p.view s) addr 8 := by
  apply h.outside.word_agree
  intro i hi r mem
  obtain rfl := List.mem_singleton.mp mem
  rintro ⟨v, present, conflict⟩
  exact apart v present _ (inside i hi) conflict

theorem slotAlign (e : Entry c p s) (k : Nat) (aligned : k % 8 = 0) :
    (c.stackWord k).toNat % 8 = 0 := by
  apply stack_slot _ _ aligned
  rw [show c.frameBase.toNat = _ from workTop e]
  have := e.stackFits
  have := e.stackAligned
  omega

end Libp2p.OnSent.RISCV64
