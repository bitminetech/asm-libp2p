import Proofs.PendFreeRISCV64Setup
import Proofs.PendFreeRISCV64Flag
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.PendFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def leaf (b : Address) := b-64656
def enterLeaf (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 9 s) .nextPC (leaf base)) .x1
    (sequentialTarget base 9)) .PC (leaf base)

theorem transfer (e : Boundary c p s) (l : Live c p s t 9) :
    Edge c 9 t (enterLeaf c.base t) ∧ Stable p s (enterLeaf c.base t) := by
  have prep : Stable p s (prepared c.base 9 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 9 t).regs.get? .PC = some (sitePC c.base 9) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 9 + (-64692#21).signExtend 64 = leaf c.base := by
    change c.base + 36#64 + (-64692#21).signExtend 64 = c.base - 64656
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 9 + (-64692#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.leafEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 9 t) (sitePC c.base 9) (sequentialTarget c.base 9)
    (-64692#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAddress (b : Address) : sequentialTarget b 9 = b+40 := by
  change b + 36#64 + 4#64 = b + 40#64
  rw [BitVec.add_assoc]; rfl

theorem enter_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLeaf b s).regs.get? r = s.regs.get? r := by
  rw [enterLeaf,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next



structure Staged (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  mem : t.mem = (saved c p s).mem
  pc : t.regs.get? .PC = some c.leaf.base
  ra : t.regs.get? .x1 = some c.leaf.caller
  sp : t.regs.get? .x2 = some c.frame
  state : t.regs.get? .x10 = some c.state
  arg : t.regs.get? .x11 = some c.slot

theorem enter (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (before c) u ∧ Staged c p s u := by
  obtain ⟨t,first,l6,base,stack,ptr,value,mem⟩ := setup e
  obtain ⟨edge6,l7⟩ := flagStep e l6 ptr
  let t7 := flagged c p t
  have data : t7.regs.get? .x6 = some c.q.heap.offset :=
    (flagOther _ _ _ _ (by decide) (by decide)).trans value
  have sp7 : t7.regs.get? .x2 = some c.frame :=
    (flagOther _ _ _ _ (by decide) (by decide)).trans stack
  let t8 := storeAdvanced p c.base 7 t7 c.slot c.q.heap.offset
  obtain ⟨h7,l8⟩ := l7.store (j := 8) (word := c.q.heap.offset) (ptr := c.frame) (a := c.slot) e
    (.Regidx 6) (.Regidx 2) 8 rfl (.inr (.inl rfl)) (slot_aligned e) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp7))
    (reg6 _ _ ((prepare_read (by decide)).trans data)) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.slot,8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp7]; rfl
  have sp8 : t8.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp7
  let t9 := advanceRegister c.base 8 t8 .x11 c.slot
  obtain ⟨h8,l9⟩ := l8.writeReg (j := 9) e .x11 c.slot rfl (by decide) rfl
    (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 8#12 c.frame
      (read_x2 _ _ ((prepare_read (by decide)).trans sp8)) (put11 _ _))
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  obtain ⟨h9,st⟩ := transfer e l9
  have edge9 : Recorded c (event c.base 9) t9 (enterLeaf c.base t9) := h9.recorded rfl
  have last : Segment c.base c.caller t ((before c).drop 6) (enterLeaf c.base t9) :=
    edge6 (edge7 (edge8 (edge9 (.done _))))
  refine ⟨enterLeaf c.base t9,first.append last,st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · change (patchWord (MuxRst.RISCV64.patchU32 t (p.physical (c.record+4)) 0) (p.physical c.slot) c.q.heap.offset).mem = _
    unfold saved clear zero32 storeWord
    rw [← show c.record = record c.state c.q from rfl]
    have step := MuxRst.RISCV64.patchU32_mem_congr t (storeWord p (spills c p s) (c.record+24) 0)
      (p.physical (c.record+4)) 0 mem
    exact VarintLength.RISCV64.patchWord_mem_congr _ _ (p.physical c.slot) c.q.heap.offset step
  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put,linkAddress]; rfl
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp8
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),flagOther _ _ _ _ (by decide) (by decide)]
    exact base
  rw [enter_other _ _ _ (by decide) (by decide) (by decide)]
  exact advance_known _ _ _ _ _ (by decide)

end Libp2p.PendFree.RISCV64
