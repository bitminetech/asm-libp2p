import Proofs.SeenAddRISCV64Stack
import Proofs.SeenAddRISCV64Branch
noncomputable section
namespace Libp2p.SeenAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)

theorem fixed (v : Valid q) {i : Nat} (hi : i ≤ 1992) : i ≤ q.extent :=
  Nat.le_trans hi (Nat.le_trans (by decide : 1992 ≤ 2008) v.header)

theorem statePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ c.q.extent) {x : Address}
    (ha : AtByte (c.state+word i) 8 x) : c.stateMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show i+j < c.q.extent by omega)

theorem readFixed (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1992)
    (h : Delta p c.localMem.Contains s t) :
    loadWord p t (c.state+word i) = loadWord p s (c.state+word i) := by
  apply Delta.read e h (fun _ g => .inl g)
    (fun _ g => .inr (.inl (statePart e (fixed e.valid hi) g)))
  exact fun _ g => e.disjoint _ (statePart e (fixed e.valid hi) g)


theorem startRun (e : Boundary c p s) :
    ∃ u, SegmentAt c s (startPath c) u ∧ Live c p s u (if full c.q then 8 else 15) ∧
      u.mem = (spills c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-48#12) input
  have adjust : c.stack + (-48#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have sp1 : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : m1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let m2 := storeAdvanced p c.base 1 m1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl (.inl rfl)) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+8) (c.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 10) (.Regidx 2) 8 rfl (.inl (.inr (.inl rfl)) : c.writable (c.frame+8)) (alignWrite e (.inl (.inr (.inl rfl)) : c.writable (c.frame+8))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+8,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (c.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 11) (.Regidx 2) 16 rfl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+16)) (alignWrite e (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+16))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr3]; rfl
  have ptr4 : m4.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have val4 : m4.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+24) (c.output)
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (word:=c.output) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 12) (.Regidx 2) 24 rfl (.inl (.inr (.inr (.inr (rfl)))) : c.writable (c.frame+24)) (alignWrite e (.inl (.inr (.inr (.inr (rfl)))) : c.writable (c.frame+24))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr4))
    (reg12 _ _ ((prepare_read (by decide)).trans val4)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+24,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr4]; rfl
  have d : Delta p c.localMem.Contains s m5 := (spillChange e).same rfl
  have ptr5 : m5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have ok5 : c.readable (c.state+1536) 8 := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read5 : loadWord p m5 (c.state+1536) = word c.q.used := by
    exact (readFixed e 1536 (by decide) d).trans e.inputs.used
  let m6 := advanceRegister c.base 5 m5 .x14 (word c.q.used)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=(c.state)) (a:=c.state+1536) (word:=word c.q.used) e
    (.Regidx 10) (.Regidx 14) 1536 .x14 id rfl ok5 (alignRead e ok5) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put14 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.state+1536,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x10).map (fun y => (y + (1536#64),8))) = _
    rw [ptr5]; rfl
  have ptr6 : m6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have ok6 : c.readable (c.state+1376) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read6 : loadWord p m6 (c.state+1376) = word c.q.capacity := by
    exact (readFixed e 1376 (by decide) (t:=m6) (d.same rfl)).trans e.inputs.capacity
  let m7 := advanceRegister c.base 6 m6 .x15 (word c.q.capacity)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=(c.state)) (a:=c.state+1376) (word:=word c.q.capacity) e
    (.Regidx 10) (.Regidx 15) 1376 .x15 id rfl ok6 (alignRead e ok6) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put15 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.state+1376,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x10).map (fun y => (y + (1376#64),8))) = _
    rw [ptr6]; rfl
  have bl : m7.regs.get? .x14 = some (word c.q.used) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have br : m7.regs.get? .x15 = some (word c.q.capacity) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  let m8 := go c.base 7 15 m7 ((word c.q.used).toNat < (word c.q.capacity).toNat)
  obtain ⟨h7,l8⟩ := l7.choose (j:=15) (k:=8) e rfl ((word c.q.used).toNat < (word c.q.capacity).toNat) (branch7 e l7 bl br)
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl

  have cond : (if (word c.q.used).toNat < (word c.q.capacity).toNat then (15 : Fin 63) else 8) =
      (if full c.q then 8 else 15) := by
    by_cases f : full c.q
    · rw [if_pos f,if_neg (Nat.not_lt.mpr (e.valid.fullTest.mpr f))]
    · rw [if_neg f,if_pos (Nat.lt_of_not_ge (mt e.valid.fullTest.mp f))]
  rw [cond] at l8
  refine ⟨m8,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (.done _)))))))),l8,go_mem _ _ _ _ _,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]

end Libp2p.SeenAdd.RISCV64
