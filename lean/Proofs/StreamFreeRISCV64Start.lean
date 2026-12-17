import Proofs.StreamFreeRISCV64Stack
import Proofs.StreamFreeRISCV64Transfer
noncomputable section
namespace Libp2p.StreamFree.RISCV64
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

theorem startRun (e : Boundary c p s) :
    ∃ u, SegmentAt c s (startPath c) u ∧ Stable p s u ∧
      Args c u c.queue.base c.queue.caller c.state c.request ∧ u.mem = (spills c p s).mem := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-32#12) input
  have adjust : c.stack + (-32#12).signExtend 64 = c.frame := by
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
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,e.statePtr,e.requestPtr,BitVec.add_zero]
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,e.statePtr,e.requestPtr,BitVec.add_zero]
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
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,e.statePtr,e.requestPtr,BitVec.add_zero]
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,e.statePtr,e.requestPtr,BitVec.add_zero]
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (c.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 11) (.Regidx 2) 16 rfl (.inl (.inr (.inr (rfl))) : c.writable (c.frame+16)) (alignWrite e (.inl (.inr (.inr (rfl))) : c.writable (c.frame+16))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr3]; rfl
  let m5 := enterQueue c.base m4
  obtain ⟨h4,stable⟩ := transferQueue e l4
  have r4 : Recorded c (event c.base 4) m4 m5 := h4.recorded rfl
  refine ⟨m5,r0 (r1 (r2 (r3 (r4 (.done _))))),stable,⟨read_put _ _ _,?_,?_,?_,?_⟩,rfl⟩
  · change (enterQueue c.base m4).regs.get? .x1 = _
    rw [enterQueue,read_put_other _ _ _ _ (by decide),read_put,linkQueue]; rfl
  all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,e.statePtr,e.requestPtr,BitVec.add_zero]

theorem prepareRpc (e : Boundary c p s) (l : Live c p s t 5) (mem : t.mem = (queued c p s).mem)
    (d : Delta p c.edits (spills c p s) t) (x2 : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (rpcPath c) u ∧ Stable p s u ∧
      Args c u c.rpc.base c.rpc.caller c.state (c.request+8) ∧ u.mem = (queued c p s).mem := by
  let m5 := t
  have l5 := l
  have ptr5 : m5.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok5 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read5 : loadWord p m5 (c.frame+8) = c.state := by
    exact keep8 e (d)
  let m6 := advanceRegister c.base 5 m5 .x10 (c.state)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok5 (alignRead e ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put10 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+8,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr5]; rfl
  have ptr6 : m6.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok6 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inr (.inr (rfl)))⟩
  have read6 : loadWord p m6 (c.frame+16) = c.request := by
    exact keep16 e (d.same (u:=m6) rfl)
  let m7 := advanceRegister c.base 6 m6 .x11 (c.request)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok6 (alignRead e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put11 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+16,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr6]; rfl
  have src7 : m7.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 m7) _ (.Regidx 11) (.Regidx 11) 8 _
    (reg11 _ _ ((prepare_read (by decide)).trans src7)) (put11 _ _)
  let m8 := advanceRegister c.base 7 m7 .x11 (c.request+8)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x11 (c.request+8) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  let m9 := enterRpc c.base m8
  obtain ⟨h8,stable⟩ := transferRpc e l8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  refine ⟨m9,r5 (r6 (r7 (r8 (.done _)))),stable,⟨read_put _ _ _,?_,?_,?_,?_⟩,mem⟩
  · change (enterRpc c.base m8).regs.get? .x1 = _
    rw [enterRpc,read_put_other _ _ _ _ (by decide),read_put,linkRpc]; rfl
  all_goals simp (disch := decide) only [m9,m8,m7,m6,m5,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]

theorem prepareProps (e : Boundary c p s) (l : Live c p s t 9) (mem : t.mem = (freed c p s).mem)
    (d : Delta p c.edits (spills c p s) t) (x2 : t.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c t (propsPath c) u ∧ Stable p s u ∧
      Args c u c.props.base c.props.caller c.state (c.request+16) ∧ u.mem = (freed c p s).mem := by
  let m9 := t
  have l9 := l
  have ptr9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok9 : c.readable (c.frame+8) 8  := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read9 : loadWord p m9 (c.frame+8) = c.state := by
    exact keep8 e (d)
  let m10 := advanceRegister c.base 9 m9 .x10 (c.state)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok9 (alignRead e ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9))
    read9 put10 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+8,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr9]; rfl
  have ptr10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ok10 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (.inr (.inr (rfl)))⟩
  have read10 : loadWord p m10 (c.frame+16) = c.request := by
    exact keep16 e (d.same (u:=m10) rfl)
  let m11 := advanceRegister c.base 10 m10 .x11 (c.request)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+16) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok10 (alignRead e ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put11 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr10]; rfl
  have src11 : m11.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]
  have ex11 := Observed.RISCV64.execute_addi (prepared c.base 11 m11) _ (.Regidx 11) (.Regidx 11) 16 _
    (reg11 _ _ ((prepare_read (by decide)).trans src11)) (put11 _ _)
  let m12 := advanceRegister c.base 11 m11 .x11 (c.request+16)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x11 (c.request+16) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  let m13 := enterProps c.base m12
  obtain ⟨h12,stable⟩ := transferProps e l12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  refine ⟨m13,r9 (r10 (r11 (r12 (.done _)))),stable,⟨read_put _ _ _,?_,?_,?_,?_⟩,mem⟩
  · change (enterProps c.base m12).regs.get? .x1 = _
    rw [enterProps,read_put_other _ _ _ _ (by decide),read_put,linkProps]; rfl
  all_goals simp (disch := decide) only [m13,m12,m11,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterQueue_other,enterRpc_other,enterProps_other,x2,BitVec.add_zero]

end Libp2p.StreamFree.RISCV64
