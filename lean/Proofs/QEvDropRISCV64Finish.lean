import Proofs.QEvDropRISCV64Reference

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}


structure Resumed (c : Call) (p : Placement) (s t : Machine) : Prop where
  site : AtSite c p s t 30
  stack : t.regs.get? .x2 = some c.frameBase
  link : mappedBytes (p.view t) (c.slot 72) 8 = c.returnPC
  matchesRef : referenceMatch c p s t
  outside : Outside c p s t

theorem resumed (e : Entry c p s) (h : Ready c p s t) :
    ∃ u events, ClosedRun c p t (events.map Sum.inr) u ∧ middleTrace c events ∧ Resumed c p s u := by
  obtain ⟨u,events,path,tr,returned,frame,status,mem⟩ := invoke e h
  refine ⟨u,events,path,tr,⟨h.stable.afterCopy frame.stable, ⟨?_, frame.image_preserved
    (e.leafGrants t h.stable) h.loaded.leaf⟩, returned⟩,
    (frame.stable.1.registers .x2 rfl).trans h.stack, ?_, copyResult e h mem status, ?_⟩
  · intro k hk
    have inside := region_contains_offset c.text e.textValid k
      (Nat.lt_of_lt_of_le hk (by decide : image.length ≤ executableExtent))
    rw [frame.view_outside (c.base + BitVec.ofNat 64 k) (fun b hb => e.stateText b hb _ inside)]
    exact h.loaded.wrapper k hk
  · refine Eq.trans ?_ h.saved.link
    apply MplexHeader.RISCV64.mapped_equal
    intro j hj
    exact frame.view_outside _ (fun b hb => Ne.symm (e.frameState _
      (slotSpan e.frameValid 72 (by decide : 72 + 8 ≤ 80) j hj) b hb))
  · intro a away state
    refine (frame.outside a ?_).trans (h.saved.outside a away state)
    rintro ⟨v,hv,eq⟩
    exact state v hv eq

theorem finish (e : Entry c p s) (h : Resumed c p s t) :
    ∃ u, ClosedRun c p t ((returnTrace c).map Sum.inl) u ∧ ABI c s u ∧
      referenceMatch c p s u ∧ Stable p s u ∧ Outside c p s u := by
  let t31 := advanceRegister c.base 30 t .x1 c.returnPC
  have step30 : ClosedStep c p 30 (wrapperEvent c 30 (some (false,c.slot 72,8))) t t31 := by
    refine ClosedStep.load e h.site.stable h.site.loaded 30 h.site.pc .x1 _ id (by decide)
      (.Regidx 2) (.Regidx 1) 72 rfl c.frameBase (c.slot 72) rfl (.inr (.inr (.inl rfl)))
      (stack_slot c 72 (by decide) (frame_aligned e.stackAligned e.stackFits)) h.link
      ⟨c.frame, by simp [Call.regions], slotSpan e.frameValid 72 (by decide)⟩
      (fun m eq => read2 m _ (read_prepared eq (by decide) h.stack)) (fun _ => rfl) ?_
    change wrapperEvent c 30 ((t.regs.get? .x2).map fun sp => (false,sp + 72,8)) = _
    rw [h.stack]
    rfl
  have at31 : AtSite c p s t31 31 := h.site.register _ _ rfl rfl
  have val31 : t31.regs.get? .x1 = some c.returnPC := updated _ (by decide)
  have sp31 : t31.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.stack
  have rc31 : t31.regs.get? .x10 = some 0#64 :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.matchesRef.1
  let t32 := advanceRegister c.base 31 t31 .x2 c.stack
  have step31 : ClosedStep c p 31 (wrapperEvent c 31) t31 t32 := by
    refine ClosedStep.writeRegister e at31.stable at31.loaded 31 at31.pc .x2 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 80 c.frameBase
      (read2 m _ (read_prepared eq (by decide) sp31)) ?_
    change (wX_bits (.Regidx 2) (c.stack - 80#64 + 80#64)).run m = _
    rw [BitVec.sub_add_cancel]
    rfl
  have at32 : AtSite c p s t32 32 := at31.register _ _ rfl rfl
  have sp32 : t32.regs.get? .x2 = some c.stack := updated _ (by decide)
  have link : t32.regs.get? .x1 = some c.returnPC :=
    (unchanged _ (by decide) (by decide) (by decide)).trans val31
  have rc32 : t32.regs.get? .x10 = some 0#64 :=
    (unchanged _ (by decide) (by decide) (by decide)).trans rc31

  let v := returns c.base c.returnPC t32
  have last := exitEdge e at32 link
  have stable : Stable p s v :=
    ((at32.stable.put .nextPC _ rfl).put .nextPC c.returnPC rfl).put .PC c.returnPC rfl
  refine ⟨v,register_chain step30 (register_chain step31 (register_chain last (.done _))),
    ⟨read_put _ _ _, ?_, ?_, stable.registers⟩, ⟨?_,h.matchesRef.2⟩, stable,h.outside⟩
  · simpa (disch := decide) only [v, returns, prepare, read_put_other] using sp32
  · simpa (disch := decide) only [v, returns, prepare, read_put_other] using link
  · simpa (disch := decide) only [v, returns, prepare, read_put_other] using rc32

theorem execution (e : Entry c p s) :
    ∃ middle t, ClosedRun c p s (trace c middle) t ∧ middleTrace c middle ∧
      ABI c s t ∧ referenceMatch c p s t ∧ Stable p s t ∧ Outside c p s t := by
  obtain ⟨a,_,start,loop⟩ := scanned e
  obtain ⟨b,left,hb⟩ := stage e loop
  obtain ⟨d,right,hd⟩ := prepared e hb
  obtain ⟨f,events,leaf,tr,hf⟩ := resumed e hd
  obtain ⟨v,last,post⟩ := finish e hf
  have setupPath := left.append right
  rw [← List.map_append, List.take_append_drop] at setupPath
  refine ⟨events,v,?_,tr,post⟩
  rw [trace, List.map_append, List.map_append]
  exact (((start.append setupPath).append leaf).append last)

end Libp2p.QEvDrop.RISCV64
