import Proofs.ConnFreeRISCV64Counter
import Proofs.ConnFreeRISCV64Setup
import Proofs.ConnFreeRISCV64Flag
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.ConnFree.RISCV64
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


def leaf (b : Address) := b-17680
def enterLeaf (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 12 s) .nextPC (leaf base)) .x1
    (sequentialTarget base 12)) .PC (leaf base)

theorem transfer (e : Boundary c p s) (l : Live c p s t 12) :
    Edge c 12 t (enterLeaf c.base t) ∧ Stable p s (enterLeaf c.base t) := by
  have prep : Stable p s (prepared c.base 12 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 12 t).regs.get? .PC = some (sitePC c.base 12) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 12 + (-17728#21).signExtend 64 = leaf c.base := by
    change c.base + 48#64 + (-17728#21).signExtend 64 = c.base - 17680
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 12 + (-17728#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.leafEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 12 t) (sitePC c.base 12) (sequentialTarget c.base 12)
    (-17728#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAddress (b : Address) : sequentialTarget b 12 = b+52 := by
  change b + 48#64 + 4#64 = b + 52#64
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
  have val7 : t7.regs.get? .x6 = some c.q.heap.offset :=
    (flagOther _ _ _ _ (by decide) (by decide)).trans value
  have sp7 : t7.regs.get? .x2 = some c.frame :=
    (flagOther _ _ _ _ (by decide) (by decide)).trans stack
  have state7 : t7.regs.get? .x10 = some c.state :=
    (flagOther _ _ _ _ (by decide) (by decide)).trans base
  have mem7 : t7.mem = (clear (storeWord p) (zero32 p) c.state c.q (spills c p s)).mem := by
    unfold clear zero32
    exact MuxRst.RISCV64.patchU32_mem_congr t (storeWord p (spills c p s) (c.record+128) 0)
      (p.physical (c.record+4)) 0 mem
  obtain ⟨t10,mid,l10,state10,sp10,data,mem10⟩ := debitCount e l7 state7 sp7 val7 mem7
  let t11 := storeAdvanced p c.base 10 t10 c.slot c.q.heap.offset
  obtain ⟨h10,l11⟩ := l10.store (j := 11) (word := c.q.heap.offset) (ptr := c.frame) (a := c.slot) e
    (.Regidx 6) (.Regidx 2) 8 rfl (.inr (.inl rfl)) (slot_aligned e) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp10))
    (reg6 _ _ ((prepare_read (by decide)).trans data)) rfl
  have edge10 : Recorded c (event c.base 10 (some (c.slot,8))) t10 t11 := by
    apply h10.recorded
    change event c.base 10 ((t10.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [sp10]; rfl
  have sp11 : t11.regs.get? .x2 = some c.frame :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans sp10
  let t12 := advanceRegister c.base 11 t11 .x11 c.slot
  obtain ⟨h11,l12⟩ := l11.writeReg (j := 12) e .x11 c.slot rfl (by decide) rfl
    (Observed.RISCV64.execute_addi _ _ (.Regidx 2) (.Regidx 11) 8#12 c.frame
      (read_x2 _ _ ((prepare_read (by decide)).trans sp11)) (put11 _ _))
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  obtain ⟨h12,st⟩ := transfer e l12
  have edge12 : Recorded c (event c.base 12) t12 (enterLeaf c.base t12) := h12.recorded rfl
  have last : Segment c.base c.caller t10 ((before c).drop 10) (enterLeaf c.base t12) :=
    edge10 (edge11 (edge12 (.done _)))
  have seg : Segment c.base c.caller s (before c) (enterLeaf c.base t12) :=
    first.append (edge6 (mid.append last))
  refine ⟨enterLeaf c.base t12,seg,st,?_,read_put _ _ _,?_,?_,?_,?_⟩
  · unfold saved storeWord
    exact VarintLength.RISCV64.patchWord_mem_congr t10 _ (p.physical c.slot) c.q.heap.offset mem10
  · rw [enterLeaf,read_put_other _ _ _ _ (by decide),read_put,linkAddress]; rfl
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp11
  · rw [enter_other _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact state10
  rw [enter_other _ _ _ (by decide) (by decide) (by decide)]
  exact advance_known _ _ _ _ _ (by decide)

end Libp2p.ConnFree.RISCV64
