import Proofs.GossipOutReadyRISCV64Flags
noncomputable section
namespace Libp2p.GossipOutReady.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧
      Ready c p s u (if advertise c.q = 0 then 15 else 13) (marked c p s) ∧
      u.regs.get? .x10 = some c.state := by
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
  have eq4 : m4.mem = (spills c p s).mem := rfl
  have ptr4 : m4.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have ok4 : c.readable (c.request+16) 8  := ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩
  have read4 : loadWord p m4 (c.request+16) = c.q.peer := by
    rw [sameRead p eq4]
    exact (protectRead e (savedStart e).delta 16 (by decide)).trans e.header.2.2.1
  let m5 := advanceRegister c.base 4 m4 .x12 (c.q.peer)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.request) (a:=c.request+16) (word:=c.q.peer) e
    (.Regidx 11) (.Regidx 12) 16 .x12 id rfl ok4 (alignRead e ok4) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr4))
    read4 put12 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.request+16,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x11).map (fun y => (y + (16#64),8))) = _
    rw [ptr4]; rfl
  have ptr5 : m5.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have val5 : m5.regs.get? .x12 = some (c.q.peer) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+88) (c.q.peer)
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (word:=c.q.peer) (ptr:=c.frame) (a:=c.frame+88) e
    (.Regidx 12) (.Regidx 2) 88 rfl (ok88 c) (alignWrite e (ok88 c)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr5))
    (reg12 _ _ ((prepare_read (by decide)).trans val5)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+88,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map (fun y => (y + (88#64),8))) = _
    rw [ptr5]; rfl
  have lhs6 : m6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have rhs6 : m6.regs.get? .x12 = some (c.q.peer) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have ex6 := Observed.RISCV64.execute_add (prepared c.base 6 m6) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs6)) (reg12 _ _ ((prepare_read (by decide)).trans rhs6)) (put12 _ _)
  let m7 := advanceRegister c.base 6 m6 .x12 (c.state + c.q.peer)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x12 (c.state + c.q.peer) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have eq7 : m7.mem = (storeWord p (spills c p s) (c.frame+88) c.q.peer).mem :=
    storeEq (t:=m5) eq4 _ _ p
  have ptr7 : m7.regs.get? .x12 = some (c.state+c.q.peer) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have ok7 : c.readable (c.state+c.q.peer+72) 8 := ⟨rfl,.inl (okPeer c)⟩
  have read7 : loadWord p m7 (c.state+c.q.peer+72) = c.q.flags := by
    rw [sameRead p eq7]
    exact flagRead e
  let m8 := advanceRegister c.base 7 m7 .x13 (c.q.flags)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.state+c.q.peer) (a:=c.state+c.q.peer+72) (word:=c.q.flags) e
    (.Regidx 12) (.Regidx 13) 72 .x13 id rfl ok7 (alignRead e ok7) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put13 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.state+c.q.peer+72,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x12).map (fun y => (y + (72#64),8))) = _
    rw [ptr7]; rfl
  have d5 := Delta.word e (savedStart e).delta (ok88 c) (wordOwned e (ok88 c)) c.q.peer
  have ptr8 : m8.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have ok8 : c.readable (c.request+24) 8  := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read8 : loadWord p m8 (c.request+24) = mask c.q := by
    rw [sameRead p (show m8.mem = (storeWord p (spills c p s) (c.frame+88) c.q.peer).mem from eq7)]
    exact (protectRead e d5 24 (by decide)).trans e.header.2.2.2.1
  let m9 := advanceRegister c.base 8 m8 .x14 (mask c.q)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.request) (a:=c.request+24) (word:=mask c.q) e
    (.Regidx 11) (.Regidx 14) 24 .x14 id rfl ok8 (alignRead e ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.request+24,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr8]; rfl
  have lhs9 : m9.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have rhs9 : m9.regs.get? .x14 = some (mask c.q) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have ex9 := execute_or (prepared c.base 9 m9) _ (.Regidx 14) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs9)) (reg14 _ _ ((prepare_read (by decide)).trans rhs9)) (put13 _ _)
  let m10 := advanceRegister c.base 9 m9 .x13 (c.q.flags ||| mask c.q)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x13 (c.q.flags ||| mask c.q) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have ptr10 : m10.regs.get? .x12 = some (c.state+c.q.peer) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have val10 : m10.regs.get? .x13 = some (c.q.flags ||| mask c.q) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  let m11 := storeAdvanced p c.base 10 m10 (c.state+c.q.peer+72) (c.q.flags ||| mask c.q)
  obtain ⟨h10,l11⟩ := l10.store (j:=11) (word:=c.q.flags ||| mask c.q) (ptr:=c.state+c.q.peer) (a:=c.state+c.q.peer+72) e
    (.Regidx 13) (.Regidx 12) 72 rfl (okPeer c) (alignWrite e (okPeer c)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr10))
    (reg13 _ _ ((prepare_read (by decide)).trans val10)) rfl
  have r10 : Recorded c (event c.base 10 (some (c.state+c.q.peer+72,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x12).map (fun y => (y + (72#64),8))) = _
    rw [ptr10]; rfl
  have eq11 : m11.mem = (marked c p s).mem :=
    storeEq (t:=m10) (m:=storeWord p (spills c p s) (c.frame+88) c.q.peer) eq7 (c.state+c.q.peer+72) (c.q.flags ||| mask c.q) p
  have ptr11 : m11.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]
  have ok11 : c.readable (c.request+32) 8  := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read11 : loadWord p m11 (c.request+32) = advertise c.q := by
    rw [sameRead p eq11]
    exact (protectRead e (savedMark e).delta 32 (by decide)).trans e.header.2.2.2.2
  let m12 := advanceRegister c.base 11 m11 .x13 (advertise c.q)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.request) (a:=c.request+32) (word:=advertise c.q) e
    (.Regidx 11) (.Regidx 13) 32 .x13 id rfl ok11 (alignRead e ok11) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr11))
    read11 put13 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.request+32,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map (fun y => (y + (32#64),8))) = _
    rw [ptr11]; rfl
  have val : m12.regs.get? .x13 = some (advertise c.q) := advance_known _ _ _ _ _ (by decide)
  let u := go c.base 12 15 m12 (advertise c.q = 0)
  obtain ⟨edge,l⟩ := l12.choose (j:=15) (k:=13) e rfl (advertise c.q = 0) (branch12 e l12 val)
  have r12 : Recorded c (event c.base 12) m12 u := edge.recorded rfl
  refine ⟨u,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (.done _))))))))))))),⟨l,?_,(go_mem _ _ _ _ _).trans eq11⟩,?_⟩
  all_goals simp (disch := decide) only [u,go_other,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,e.statePtr,e.requestPtr]

end Libp2p.GossipOutReady.RISCV64
