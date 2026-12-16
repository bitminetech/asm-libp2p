import Proofs.GSAnnounceRISCV64Saved
noncomputable section
namespace Libp2p.GSAnnounce.RISCV64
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


theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧ Ready c p s u 6 (spills c p s) ∧
      u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some c.q.start ∧
      u.regs.get? .x14 = some (word c.q.rows.length) := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-128#12) input
  have adjust : c.stack + (-128#12).signExtend 64 = c.frame := by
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
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+8) (c.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 10) (.Regidx 2) 8 rfl (ok8 c) (alignWrite e (ok8 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+8,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (c.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 11) (.Regidx 2) 16 rfl (ok16 c) (alignWrite e (ok16 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr3]; rfl
  have ptr4 : m4.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have ok4 : c.readable (c.request+8) 8 := ⟨rfl,.inr (.inr (.inl rfl))⟩
  have read4 : loadWord p m4 (c.request+8) = word c.q.rows.length := by
    exact (protectRead e (savedStart e).delta 8 (by decide)).trans e.header.2.1
  let m5 := advanceRegister c.base 4 m4 .x14 (word c.q.rows.length)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.request) (a:=c.request+8) (word:=word c.q.rows.length) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok4 (alignRead e ok4) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr4))
    read4 put14 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.request+8,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (8#64),8))) = _
    rw [ptr4]; rfl
  have ptr5 : m5.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.requestPtr]
  have ok5 : c.readable c.request 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read5 : loadWord p m5 c.request = c.q.start := by
    have rd := protectRead e (savedStart e).delta 0 (by decide)
    simp [word] at rd
    exact rd.trans e.header.1
  let m6 := advanceRegister c.base 5 m5 .x12 c.q.start
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.request) (a:=c.request) (word:=c.q.start) e
    (.Regidx 11) (.Regidx 12) 0 .x12 id rfl ok5 (alignRead e ok5) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr5)) read5 put12 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.request,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr5]; simp
  refine ⟨m6,r0 (r1 (r2 (r3 (r4 (r5 (.done _)))))),⟨l6,?_,rfl⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]

end Libp2p.GSAnnounce.RISCV64
