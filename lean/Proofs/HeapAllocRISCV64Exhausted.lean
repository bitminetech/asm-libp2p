import Proofs.HeapAllocRISCV64Frame
noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {k j pos : Nat}

theorem runExhausted (e : Boundary c p s) (lo : 6 ≤ j) (le : j ≤ c.q.top) (empty : c.q.first c.q.top = none)
    (h : Seeking c p s t j c.q.top) :
    ∃ u, Segment c.base c.caller t (record c (.exhausted c.q.top)) u ∧ Done c p s u ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.exhausted c.q.top))).mem := by
  let t0 := t
  have l0 := h.live
  have low := Nat.le_trans lo le
  have top : c.q.top ≤ c.q.top := Nat.le_refl _
  have hs := headSlot e.valid top
  have entry := e.fields.first _ low top
  rw [empty] at entry
  change _ = nilLink at entry
  have eq14 : (c.state+word (head c.q.top)) + 0#64 = c.state+word (head c.q.top) := by rw [BitVec.add_zero]
  have read14 : loadWord p t0 (c.state+word (head c.q.top)) = nilLink := by
    rw [sameRead p (show t0.mem = s.mem from h.mem)]
    exact entry
  let t1 := advanceRegister c.base 14 t0 .x17 (nilLink)
  obtain ⟨h14,l1⟩ := l0.load (j:=15) (ptr:=(c.state+word (head c.q.top))) (a:=c.state+word (head c.q.top)) (word:=nilLink) e
    (.Regidx 15) (.Regidx 17) 0 .x17 id rfl (readSlot (hs)) (aligned_offset _ (head c.q.top) e.stateAligned (hs).1) eq14
    (reg15 _ _ ((prepare_read (by decide)).trans h.hd)) read14 put17 rfl (by decide) rfl
  have edge14 : Recorded c (event c.base 14 (some (c.state+word (head c.q.top),8))) t0 t1 := by
    apply h14.recorded
    change event c.base 14 ((t0.regs.get? .x15).map (fun x => (x + 0#64,8))) = _
    rw [h.hd,Option.map_some,eq14]
  have at1_17 : t1.regs.get? .x17 = some (nilLink) := advance_known _ _ _ _ _ (by decide)
  have at1_7 : t1.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.nil
  have ex15 := branch15 e l1 at1_17 at1_7
  have test15 : ¬((nilLink) ≠ (nilLink)) := fun g => g rfl
  dsimp only at ex15
  erw [if_neg test15] at ex15
  let t2 := proceed c.base 15 t1
  obtain ⟨h15,l2⟩ := l1.fall (j:=16) e rfl ex15
  have edge15 : Recorded c (event c.base 15) t1 t2 := h15.recorded rfl
  have at2_14 : t2.regs.get? .x14 = some (word (2^c.q.top)) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.width
  have at2_16 : t2.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.cap
  have ex16 := branch16 e l2 at2_14 at2_16
  have test16 : ((word (2^c.q.top)) = (word c.q.capacity)) := rfl
  dsimp only at ex16
  erw [if_pos test16] at ex16
  let t3 := redirect c.base 16 52 t2
  obtain ⟨h16,l3⟩ := l2.taken (j:=52) e ex16
  have edge16 : Recorded c (event c.base 16) t2 t3 := h16.recorded rfl
  have at3_12 : t3.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.dst
  have eq52 : (c.output) + 0#64 = c.output := by rw [BitVec.add_zero]
  let t4 := storeAdvanced p c.base 52 t3 (c.output) (0#64)
  obtain ⟨h52,l4⟩ := l3.store (j:=53) (ptr:=(c.output)) (a:=c.output) (word:=(0#64))
    e (.Regidx 0) (.Regidx 12) 0 rfl (.inl rfl) e.outputAligned eq52
    (reg12 _ _ ((prepare_read (by decide)).trans at3_12)) rfl rfl
  have edge52 : Recorded c (event c.base 52 (some (c.output,8))) t3 t4 := by
    apply h52.recorded
    change event c.base 52 ((t3.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [at3_12,Option.map_some,eq52]
  obtain ⟨u,tail,st,pc,status,m⟩ := success53 e (m:=(storeWord p t (c.output) (0#64))) l4 rfl
  exact ⟨u,edge14 (edge15 (edge16 (edge52 (tail)))),⟨st,pc,status,((afterOut e 0).intact.same (storeEq h.mem _ _ p)).same m⟩,m⟩

end Libp2p.HeapAlloc.RISCV64
