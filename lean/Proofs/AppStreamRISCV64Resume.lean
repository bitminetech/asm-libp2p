import Proofs.AppStreamRISCV64Call

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x2 write_x5)
open VarintLength.RISCV64 (region_contains_offset)

variable [Placement] [Stream.RISCV64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

theorem imageAfter {c : Call} {p : Mapping} {s t u : Machine}
    (b : Boundary c p s) (image : Loaded c p t)
    (frame : Outside p t u [c.streamCall.frame, c.streamCall.out]) : Loaded c p u := by
  have same (reg : Region) (apart : physicalApart p c.wholeFrame reg)
      (a : Address) (code : reg.Contains a) : (p.view u).byteAt a = (p.view t).byteAt a := by
    change (u.mem[(p.physical a).toNat]?).getD 0 = (t.mem[(p.physical a).toNat]?).getD 0
    rw [frame (p.physical a)]
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rintro ⟨v, inside, same⟩
    rcases member with rfl | rfl
    · exact apart v (nestedFrameContains inside) a code same
    · exact apart v (resultContains b inside) a code same
  constructor
  · intro i hi
    rw [same c.text b.frameText _ (region_contains_offset _ b.textValid i (by
      rw [image_length] at hi; change i < 64; omega))]
    exact image.wrapper i hi
  · intro i hi
    rw [same c.streamText b.frameStream (leaf c.base + BitVec.ofNat 64 i) (region_contains_offset _ b.streamTextValid i (by
      rw [Stream.RISCV64.image_length] at hi; change i < 40; omega))]
    exact image.stream i hi
  · intro i hi
    have length : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
    rw [same c.slotText b.frameSlot (Stream.RISCV64.leaf (leaf c.base) + BitVec.ofNat 64 i) (region_contains_offset _ b.slotTextValid i (by
      change i < Slot.RISCV64.executableExtent; omega))]
    exact image.slot i hi

theorem write_x6 (s : Machine) (word : Address) :
    (wX_bits (r 6) word).run s = .ok () (put s .x6 word) := rfl

theorem write_x7 (s : Machine) (word : Address) :
    (wX_bits (r 7) word).run s = .ok () (put s .x7 word) := rfl

theorem resume {c : Call} {p : Mapping} {s t u : Machine}
    (b : Boundary c p s) (call : Invocation c p s t) (stable : Stable p s u)
    (pc : u.regs.get? .PC = some (sequential c.base 5))
    (sp : u.regs.get? .x2 = some c.frameBase)
    (value : mappedBytes (p.view u) (c.slot 16) 8 = BitVec.ofNat 64 (c.live p s))
    (frame : Outside p t u [c.streamCall.frame, c.streamCall.out]) :
    ∃ v, Prefix c p (c.live p s) [6,7,8] u v ∧ Active c p s v 9 ∧
      v.mem = u.mem ∧ v.regs.get? .x5 = some c.node ∧ v.regs.get? .x6 = some c.output ∧
      v.regs.get? .x7 = some (BitVec.ofNat 64 (c.live p s)) ∧
      mappedBytes (p.view v) (c.slot 24) 8 = c.caller := by
  let a := advanceRegister c.base 6 u .x5 c.node
  let d := advanceRegister c.base 7 a .x6 c.output
  let v := advanceRegister c.base 8 d .x7 (BitVec.ofNat 64 (c.live p s))
  have init : Active c p s u 6 :=
    ⟨stable, imageAfter b call.loaded frame, pc.trans (congrArg some (pc_next c.base 5 6 rfl)), sp⟩
  have savedNode := (nestedSaved b frame 0 (by decide)).trans call.savedNode
  have savedOut := (nestedSaved b frame 1 (by decide)).trans call.savedOutput
  have savedLink := (nestedSaved b frame 3 (by decide)).trans call.savedLink
  have readStack {m : Machine} {i : Fin 23} (active : Active c p s m i) :
      ∀ k, k.regs = (prepare c.base i m).regs → (rX_bits (r 2)).run k = .ok c.frameBase k :=
    fun k regs => read_x2 k _ (by rw [regs, prepare_read (by decide)]; exact active.stack)
  have slotLoan (i : Fin 4) : ∃ region ∈ c.loans, Span region (c.slot (i.val * 8)) 8 :=
    ⟨c.wholeFrame, by simp [Call.loans], b.frameSpan (slotWord c i)⟩
  have firstObs : observed c.base 6 u = wrapperEvent c (c.live p s) 6 := by
    simp only [observed, wrapperEvent, sp, Option.map_some]
    rw [Call.slot, BitVec.add_zero]
  obtain ⟨edge6, active7⟩ := init.load b (r 2) (r 5) .x5 id 0 c.frameBase (c.slot 0) c.node rfl
    (readStack init) (.inr (.inl (slotWord c 0))) rfl (slotAligned c b.stackAligned 0)
    savedNode (slotLoan 0) write_x5 (by decide) (by decide) rfl firstObs (j := 7) rfl
  have spA : a.regs.get? .x2 = some c.frameBase := active7.stack
  have secondObs : observed c.base 7 a = wrapperEvent c (c.live p s) 7 := by
    simp only [observed, wrapperEvent, spA, Option.map_some]
    rfl
  obtain ⟨edge7, active8⟩ := active7.load b (r 2) (r 6) .x6 id 8 c.frameBase (c.slot 8) c.output rfl
    (readStack active7) (.inr (.inl (slotWord c 1))) rfl (slotAligned c b.stackAligned 1)
    savedOut (slotLoan 1) write_x6 (by decide) (by decide) rfl secondObs (j := 8) rfl
  have spD : d.regs.get? .x2 = some c.frameBase := active8.stack
  have thirdObs : observed c.base 8 d = wrapperEvent c (c.live p s) 8 := by
    simp only [observed, wrapperEvent, spD, Option.map_some]
    rfl
  obtain ⟨edge8, active9⟩ := active8.load b (r 2) (r 7) .x7 id 16 c.frameBase (c.slot 16)
    (BitVec.ofNat 64 (c.live p s)) rfl
    (readStack active8) (.inr (.inl (slotWord c 2))) rfl (slotAligned c b.stackAligned 2)
    value (slotLoan 2) write_x7 (by decide) (by decide) rfl thirdObs (j := 9) rfl
  refine ⟨v, .cons edge6 (.cons edge7 (.cons edge8 (.nil _))), active9, rfl, ?_, ?_, ?_, savedLink⟩
  · exact (advance_other c.base 8 d .x7 .x5 _ (by decide) (by decide) (by decide)).trans
      ((advance_other c.base 7 a .x6 .x5 _ (by decide) (by decide) (by decide)).trans
        (advance_known c.base 6 u .x5 _ (by decide)))
  · exact (advance_other c.base 8 d .x7 .x6 _ (by decide) (by decide) (by decide)).trans
      (advance_known c.base 7 a .x6 _ (by decide))
  · exact advance_known c.base 8 d .x7 _ (by decide)

end Libp2p.AppStream.RISCV64
