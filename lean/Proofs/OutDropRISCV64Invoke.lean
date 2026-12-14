import Proofs.OutDropRISCV64Lift

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

def Unchanged (c : Call) (p : Placement) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ v, c.frame.Contains v ∨ StateWrite c v → a ≠ p.physical v) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

structure Resumed (c : Call) (p : Placement) (s t : Machine) : Prop where
  site : AtSite c p s t 21
  status : t.regs.get? .x10 = some 0#64
  stack : t.regs.get? .x2 = some c.frameBase
  words : ∀ k ∈ savedSlots, mappedBytes (p.view t) (c.slot k.val) 8 = c.savedWord k
  payloadEq : ∀ i < capacity, bytes c p t i = payload (bytes c p s) c.length c.count i
  outside : Unchanged c p s t

theorem callReturned (e : Entry c p s) (valid : accepts c.length c.count) (h : Ready c p s t)
    (frame : Copy.RISCV64.Frame p c.output t u)
    (mem : u.mem = (Copy.RISCV64.callMachine p c.copyJob (c.slot 6) c.payload t).mem)
    (returned : u.regs.get? .PC = some (resume c.base))
    (answer : u.regs.get? .x10 = some 0#64) : Resumed c p s u := by
  refine ⟨⟨h.stable.afterCopy frame.stable, ⟨?_, frame.image_preserved (copyBoundary e valid h)
    h.loaded.leaf⟩, returned⟩, answer, (frame.stable.1.registers .x2 rfl).trans h.stack,
    ?_, copied e valid h frame mem, ?_⟩
  · intro k hk
    have inside := region_contains_offset c.text e.textValid k
      (Nat.lt_of_lt_of_le hk (by decide : image.length ≤ executableExtent))
    rw [frame.view_outside (c.base + BitVec.ofNat 64 k) (fun b hb => e.bufferProtected c.text (by simp) _
      (payloadInside e (outputInside valid hb)) _ inside)]
    exact h.loaded.wrapper k hk
  · intro k hk
    refine Eq.trans ?_ (h.saved.words k hk)
    apply MplexHeader.RISCV64.mapped_equal
    intro j hj
    exact frame.view_outside _ (fun b hb => Ne.symm (e.frameProtected c.buffer (by simp) _
      (slotSpan e.frameValid k j hj) b (payloadInside e (outputInside valid hb))))
  · intro a away
    refine (frame.outside a ?_).trans (h.saved.outside a (fun v hv => away v (.inl hv)))
    rintro ⟨v,hv,eq⟩
    exact away v (.inr ⟨valid, .inr hv⟩) eq.symm

theorem invoke (e : Entry c p s) (valid : accepts c.length c.count) (h : Ready c p s t) :
    ∃ u events, ClosedPath c p events t u ∧ events.map (fun o => (o.pc,o.fetch)) = c.middle.map (packet c) ∧
      events.flatMap Event.data = c.middleAccess ∧ Resumed c p s u := by
  have perms : ∀ src dst count, (Copy.wordPlan (Copy.RISCV64.readCopyJob p t (c.slot 0))
      (c.slot 6) c.payload).2 = some (src,dst,count) →
      (∃ r ∈ c.copyInputs, Span r src count.toNat) ∧ Span c.output dst count.toNat := by
    rw [readJob h, plan valid]
    intro src dst n eq
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp_right Prod.mk.inj
    exact ⟨⟨c.payloadRegion, by simp [Call.copyInputs], inputSpan e valid⟩, destinationSpan e valid⟩
  have pc : t.regs.get? .PC = some (Copy.RISCV64.sitePC (callee c.base) 0) := by
    change t.regs.get? .PC = some (callee c.base + 0#64)
    rw [BitVec.add_zero, h.pc]
  have code : Copy.RISCV64.InvocationCode p (callee c.base) t := ⟨e.copyValid,h.loaded.leaf,e.copyEven⟩
  obtain ⟨u, first, walk, frame, mem, answer⟩ := Copy.RISCV64.invoke
    (copyBoundary e valid h) code pc (descriptorReads e) h.descriptor h.source h.dest h.link
    (evenSite e 21) (outsideResume e) perms
  rw [readJob h] at walk mem answer
  rw [plan valid] at answer
  obtain ⟨events, closed, _, data⟩ := walk.close first.returned (outsideResume e)
  obtain ⟨lifted, path', fetch, trace⟩ := liftCopy e valid closed
  simp only [Call.middle, Call.middleAccess, if_pos (show c.count ≤ c.length ∧ c.length ≤ capacity from valid)]
  exact ⟨u, lifted, path', fetch, trace.trans data, callReturned e valid h frame mem first.returned answer⟩

end Libp2p.OutDrop.RISCV64
