import Proofs.QuicStreamResetRISCV64Called
noncomputable section
namespace Libp2p.QuicStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem stepReset (e : Boundary c p s) (key : c.q.key < c.q.count) (index : c.q.index < c.q.count) (live : ¬c.q.live = 0#64) (id : c.q.id = c.q.event.stream) (fit : ¬space c.q < 56) :
    ∃ t, Segment c.base c.caller s (route c) t ∧ Called c p s t := by
  have path : route c = pathReset c := by rw [route,if_pos key,if_pos index,if_neg (show c.q.live ≠ 0 from live),if_pos id,if_neg fit]
  obtain ⟨f0,f1,f2,f3,f45,f678⟩ := e.inputs
  obtain ⟨f4,f5⟩ := f45 key index live
  have hit : matched c.q := ⟨key,index,live,id⟩
  obtain ⟨f6,f7,f8⟩ := f678 hit
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-16#12) input
  have adjust : c.stack + (-16#12).signExtend 64 = c.frame := by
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
  have ptr2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field2 : c.field (c.state+1320) := (.inl rfl)
  have ok2 : c.readable (c.state+1320) 8 := ⟨rfl,.inr field2⟩
  have read2 : loadWord p m2 (c.state+1320) = c.q.count := by
    have eq2 : m2.mem = (spills c p s).mem := rfl
    rw [sameRead p eq2,readField e field2]
    exact f0
  let m3 := advanceRegister c.base 2 m2 .x13 (c.q.count)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.state) (a:=c.state+1320) (word:=c.q.count) e
    (.Regidx 10) (.Regidx 13) 1320 .x13 (fun x => x) rfl ok2 (alignRead e ok2) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr2))
    read2 put13 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.state+1320,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x10).map (fun y => (y + (1320#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field3 : c.field (c.request+184) := (.inr (.inl rfl))
  have ok3 : c.readable (c.request+184) 8 := ⟨rfl,.inr field3⟩
  have read3 : loadWord p m3 (c.request+184) = c.q.key := by
    have eq3 : m3.mem = (spills c p s).mem := rfl
    rw [sameRead p eq3,readField e field3]
    exact f1
  let m4 := advanceRegister c.base 3 m3 .x14 (c.q.key)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.request) (a:=c.request+184) (word:=c.q.key) e
    (.Regidx 11) (.Regidx 14) 184 .x14 (fun x => x) rfl ok3 (alignRead e ok3) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr3))
    read3 put14 rfl (by decide) rfl
  have r3 : Recorded c (event c.base 3 (some (c.request+184,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x11).map (fun y => (y + (184#64),8))) = _
    rw [ptr3]; rfl
  have left4 : m4.regs.get? .x14 = some (c.q.key) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have right4 : m4.regs.get? .x13 = some (c.q.count) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m5 := proceed c.base 4 m4
  have ex4 := branch4 e l4 left4 right4
  dsimp only at ex4
  erw [if_neg (fun h => h key)] at ex4
  obtain ⟨h4,l5⟩ := l4.fall (j:=5) e rfl ex4
  have r4 : Recorded c (event c.base 4) m4 m5 := h4.recorded rfl
  have ptr5 : m5.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field5 : c.field (c.request+192) := (.inr (.inr (.inl rfl)))
  have ok5 : c.readable (c.request+192) 8 := ⟨rfl,.inr field5⟩
  have read5 : loadWord p m5 (c.request+192) = c.q.index := by
    have eq5 : m5.mem = (spills c p s).mem := rfl
    rw [sameRead p eq5,readField e field5]
    exact f2 key
  let m6 := advanceRegister c.base 5 m5 .x14 (c.q.index)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.request) (a:=c.request+192) (word:=c.q.index) e
    (.Regidx 11) (.Regidx 14) 192 .x14 (fun x => x) rfl ok5 (alignRead e ok5) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put14 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.request+192,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map (fun y => (y + (192#64),8))) = _
    rw [ptr5]; rfl
  have left6 : m6.regs.get? .x14 = some (c.q.index) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have right6 : m6.regs.get? .x13 = some (c.q.count) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m7 := proceed c.base 6 m6
  have ex6 := branch6 e l6 left6 right6
  dsimp only at ex6
  erw [if_neg (fun h => h index)] at ex6
  obtain ⟨h6,l7⟩ := l6.fall (j:=7) e rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have ptr7 : m7.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field7 : c.field (c.request+200) := (.inr (.inr (.inr (.inl rfl))))
  have ok7 : c.readable (c.request+200) 8 := ⟨rfl,.inr field7⟩
  have read7 : loadWord p m7 (c.request+200) = c.q.live := by
    have eq7 : m7.mem = (spills c p s).mem := rfl
    rw [sameRead p eq7,readField e field7]
    exact f3 key index
  let m8 := advanceRegister c.base 7 m7 .x14 (c.q.live)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.request) (a:=c.request+200) (word:=c.q.live) e
    (.Regidx 11) (.Regidx 14) 200 .x14 (fun x => x) rfl ok7 (alignRead e ok7) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put14 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.request+200,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x11).map (fun y => (y + (200#64),8))) = _
    rw [ptr7]; rfl
  have left8 : m8.regs.get? .x14 = some (c.q.live) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m9 := proceed c.base 8 m8
  have ex8 := branch8 e l8 left8
  dsimp only at ex8
  erw [if_neg live] at ex8
  obtain ⟨h8,l9⟩ := l8.fall (j:=9) e rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have ptr9 : m9.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field9 : c.field (c.request+208) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  have ok9 : c.readable (c.request+208) 8 := ⟨rfl,.inr field9⟩
  have read9 : loadWord p m9 (c.request+208) = c.q.id := by
    have eq9 : m9.mem = (spills c p s).mem := rfl
    rw [sameRead p eq9,readField e field9]
    exact f4
  let m10 := advanceRegister c.base 9 m9 .x14 (c.q.id)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.request) (a:=c.request+208) (word:=c.q.id) e
    (.Regidx 11) (.Regidx 14) 208 .x14 (fun x => x) rfl ok9 (alignRead e ok9) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr9))
    read9 put14 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.request+208,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x11).map (fun y => (y + (208#64),8))) = _
    rw [ptr9]; rfl
  have ptr10 : m10.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field10 : c.field (c.request+176) := (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have ok10 : c.readable (c.request+176) 8 := ⟨rfl,.inr field10⟩
  have read10 : loadWord p m10 (c.request+176) = c.q.event.stream := by
    have eq10 : m10.mem = (spills c p s).mem := rfl
    rw [sameRead p eq10,readField e field10]
    exact f5
  let m11 := advanceRegister c.base 10 m10 .x15 (c.q.event.stream)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.request) (a:=c.request+176) (word:=c.q.event.stream) e
    (.Regidx 11) (.Regidx 15) 176 .x15 (fun x => x) rfl ok10 (alignRead e ok10) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put15 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.request+176,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x11).map (fun y => (y + (176#64),8))) = _
    rw [ptr10]; rfl
  have left11 : m11.regs.get? .x14 = some (c.q.id) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have right11 : m11.regs.get? .x15 = some (c.q.event.stream) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m12 := proceed c.base 11 m11
  have ex11 := branch11 e l11 left11 right11
  dsimp only at ex11
  erw [if_neg (fun h => h id)] at ex11
  obtain ⟨h11,l12⟩ := l11.fall (j:=12) e rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have ptr12 : m12.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field12 : c.field (c.state+1504) := (.inr (.inr (.inr (.inr (.inr (.inr ⟨hit,(.inl rfl)⟩))))))
  have ok12 : c.readable (c.state+1504) 8 := ⟨rfl,.inr field12⟩
  have read12 : loadWord p m12 (c.state+1504) = c.q.events := by
    have eq12 : m12.mem = (spills c p s).mem := rfl
    rw [sameRead p eq12,readField e field12]
    exact f6
  let m13 := advanceRegister c.base 12 m12 .x16 (c.q.events)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.state) (a:=c.state+1504) (word:=c.q.events) e
    (.Regidx 10) (.Regidx 16) 1504 .x16 (fun x => x) rfl ok12 (alignRead e ok12) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr12))
    read12 put16 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.state+1504,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x10).map (fun y => (y + (1504#64),8))) = _
    rw [ptr12]; rfl
  have lhs13 : m13.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs13 : m13.regs.get? .x16 = some (c.q.events) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex13 := Observed.RISCV64.execute_add (prepared c.base 13 m13) _ (.Regidx 16) (.Regidx 10) (.Regidx 16) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs13)) (reg16 _ _ ((prepare_read (by decide)).trans rhs13)) (put16 _ _)
  let m14 := advanceRegister c.base 13 m13 .x16 (c.list)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x16 (c.list) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have ptr14 : m14.regs.get? .x16 = some (c.list) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field14 : c.field (c.list) := (.inr (.inr (.inr (.inr (.inr (.inr ⟨hit,(.inr (.inl rfl))⟩))))))
  have ok14 : c.readable (c.list) 8 := ⟨rfl,.inr field14⟩
  have read14 : loadWord p m14 (c.list) = c.q.event.header.size := by
    have eq14 : m14.mem = (spills c p s).mem := rfl
    rw [sameRead p eq14,readField e field14]
    exact f7
  let m15 := advanceRegister c.base 14 m14 .x17 (c.q.event.header.size)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.list) (a:=c.list) (word:=c.q.event.header.size) e
    (.Regidx 16) (.Regidx 17) 0 .x17 (fun x => x) rfl ok14 (alignRead e ok14) (BitVec.add_zero _)
    (reg16 _ _ ((prepare_read (by decide)).trans ptr14))
    read14 put17 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.list,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x16).map (fun y => (y + (0#64),8))) = _
    rw [ptr14]; simp
  have ptr15 : m15.regs.get? .x16 = some (c.list) := by
    simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field15 : c.field (c.list+16) := (.inr (.inr (.inr (.inr (.inr (.inr ⟨hit,(.inr (.inr rfl))⟩))))))
  have ok15 : c.readable (c.list+16) 8 := ⟨rfl,.inr field15⟩
  have read15 : loadWord p m15 (c.list+16) = used c.q := by
    have eq15 : m15.mem = (spills c p s).mem := rfl
    rw [sameRead p eq15,readField e field15]
    exact f8
  let m16 := advanceRegister c.base 15 m15 .x5 (used c.q)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.list) (a:=c.list+16) (word:=used c.q) e
    (.Regidx 16) (.Regidx 5) 16 .x5 (fun x => x) rfl ok15 (alignRead e ok15) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr15))
    read15 put5 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.list+16,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x16).map (fun y => (y + (16#64),8))) = _
    rw [ptr15]; rfl
  have lhs16 : m16.regs.get? .x17 = some (c.q.event.header.size) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs16 : m16.regs.get? .x5 = some (used c.q) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex16 := Observed.RISCV64.execute_sub (prepared c.base 16 m16) _ (.Regidx 5) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans lhs16)) (reg5 _ _ ((prepare_read (by decide)).trans rhs16)) (put17 _ _)
  let m17 := advanceRegister c.base 16 m16 .x17 (space c.q)
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x17 (space c.q) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 m17) _ (.Regidx 0) (.Regidx 6) 56 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 17 m17) = .ok 0#64 _ from rfl) (put6 _ _)
  let m18 := advanceRegister c.base 17 m17 .x6 (56#64)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x6 (56#64) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have left18 : m18.regs.get? .x17 = some (space c.q) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have right18 : m18.regs.get? .x6 = some (56#64) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m19 := proceed c.base 18 m18
  have ex18 := branch18 e l18 left18 right18
  dsimp only at ex18
  erw [if_neg fit] at ex18
  obtain ⟨h18,l19⟩ := l18.fall (j:=19) e rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have lhs19 : m19.regs.get? .x16 = some (c.list) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs19 : m19.regs.get? .x5 = some (used c.q) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex19 := Observed.RISCV64.execute_add (prepared c.base 19 m19) _ (.Regidx 5) (.Regidx 16) (.Regidx 7) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans lhs19)) (reg5 _ _ ((prepare_read (by decide)).trans rhs19)) (put7 _ _)
  let m20 := advanceRegister c.base 19 m19 .x7 (c.list+used c.q)
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x7 (c.list+used c.q) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have lhs20 : m20.regs.get? .x7 = some (c.list+used c.q) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex20 := Observed.RISCV64.execute_addi (prepared c.base 20 m20) _ (.Regidx 7) (.Regidx 7) 24 _
    (reg7 _ _ ((prepare_read (by decide)).trans lhs20)) (put7 _ _)
  let m21 := advanceRegister c.base 20 m20 .x7 (c.dest)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x7 (c.dest) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have lhs21 : m21.regs.get? .x5 = some (used c.q) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex21 := Observed.RISCV64.execute_addi (prepared c.base 21 m21) _ (.Regidx 5) (.Regidx 5) 32 _
    (reg5 _ _ ((prepare_read (by decide)).trans lhs21)) (put5 _ _)
  let m22 := advanceRegister c.base 21 m21 .x5 (used c.q+32)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x5 (used c.q+32) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have ptr22 : m22.regs.get? .x16 = some (c.list) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have val22 : m22.regs.get? .x5 = some (used c.q+32) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have site22 : c.output (c.list+16) := ⟨hit,fit,(.inl rfl)⟩
  have ok22 : c.writable (c.list+16) := .inr site22
  let m23 := storeAdvanced p c.base 22 m22 (c.list+16) (used c.q+32)
  obtain ⟨h22,l23⟩ := l22.store (j:=23) (word:=used c.q+32) (ptr:=c.list) (a:=c.list+16) e
    (.Regidx 5) (.Regidx 16) 16 rfl ok22 (alignWrite e ok22) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr22))
    (reg5 _ _ ((prepare_read (by decide)).trans val22)) rfl
  have r22 : Recorded c (event c.base 22 (some (c.list+16,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x16).map (fun y => (y + (16#64),8))) = _
    rw [ptr22]; rfl
  have eq22 : m22.mem = (spills c p s).mem := rfl
  have ch22 : Delta p c.edits (spills c p s) m22 := (Delta.refl _ _ _).same eq22
  have eq23 := storeEq eq22 (c.list+16) (used c.q+32) p
  have ch23 : Delta p c.edits (spills c p s) m23 := actionWrite e site22 ch22 (used c.q+32)
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _ (.Regidx 0) (.Regidx 28) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 23 m23) = .ok 0#64 _ from rfl) (put28 _ _)
  let m24 := advanceRegister c.base 23 m23 .x28 (32#64)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x28 (32#64) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x7 = some (c.dest) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have val24 : m24.regs.get? .x28 = some (32#64) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have site24 : c.output (c.dest) := ⟨hit,fit,(.inr (.inl rfl))⟩
  have ok24 : c.writable (c.dest) := .inr site24
  let m25 := storeAdvanced p c.base 24 m24 (c.dest) (32#64)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=32#64) (ptr:=c.dest) (a:=c.dest) e
    (.Regidx 28) (.Regidx 7) 0 rfl ok24 (alignWrite e ok24) (BitVec.add_zero _)
    (reg7 _ _ ((prepare_read (by decide)).trans ptr24))
    (reg28 _ _ ((prepare_read (by decide)).trans val24)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.dest,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x7).map (fun y => (y + (0#64),8))) = _
    rw [ptr24]; simp
  have eq24 : m24.mem = _ := eq23
  have ch24 : Delta p c.edits (spills c p s) m24 := ch23.same rfl
  have eq25 := storeEq eq24 (c.dest) (32#64) p
  have ch25 : Delta p c.edits (spills c p s) m25 := actionWrite e site24 ch24 (32#64)
  have ex25 := Observed.RISCV64.execute_addi (prepared c.base 25 m25) _ (.Regidx 0) (.Regidx 28) 6 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 25 m25) = .ok 0#64 _ from rfl) (put28 _ _)
  let m26 := advanceRegister c.base 25 m25 .x28 (6#64)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x28 (6#64) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have ptr26 : m26.regs.get? .x7 = some (c.dest) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have val26 : m26.regs.get? .x28 = some (6#64) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have site26 : c.output (c.dest+8) := ⟨hit,fit,(.inr (.inr (.inl rfl)))⟩
  have ok26 : c.writable (c.dest+8) := .inr site26
  let m27 := storeAdvanced p c.base 26 m26 (c.dest+8) (6#64)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (word:=6#64) (ptr:=c.dest) (a:=c.dest+8) e
    (.Regidx 28) (.Regidx 7) 8 rfl ok26 (alignWrite e ok26) rfl
    (reg7 _ _ ((prepare_read (by decide)).trans ptr26))
    (reg28 _ _ ((prepare_read (by decide)).trans val26)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.dest+8,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x7).map (fun y => (y + (8#64),8))) = _
    rw [ptr26]; rfl
  have eq26 : m26.mem = _ := eq25
  have ch26 : Delta p c.edits (spills c p s) m26 := ch25.same rfl
  have eq27 := storeEq eq26 (c.dest+8) (6#64) p
  have ch27 : Delta p c.edits (spills c p s) m27 := actionWrite e site26 ch26 (6#64)
  have ptr27 : m27.regs.get? .x7 = some (c.dest) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have val27 : m27.regs.get? .x15 = some (c.q.event.stream) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have site27 : c.output (c.dest+16) := ⟨hit,fit,(.inr (.inr (.inr (.inl rfl))))⟩
  have ok27 : c.writable (c.dest+16) := .inr site27
  let m28 := storeAdvanced p c.base 27 m27 (c.dest+16) (c.q.event.stream)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (word:=c.q.event.stream) (ptr:=c.dest) (a:=c.dest+16) e
    (.Regidx 15) (.Regidx 7) 16 rfl ok27 (alignWrite e ok27) rfl
    (reg7 _ _ ((prepare_read (by decide)).trans ptr27))
    (reg15 _ _ ((prepare_read (by decide)).trans val27)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.dest+16,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x7).map (fun y => (y + (16#64),8))) = _
    rw [ptr27]; rfl
  have eq28 := storeEq eq27 (c.dest+16) (c.q.event.stream) p
  have ch28 : Delta p c.edits (spills c p s) m28 := actionWrite e site27 ch27 (c.q.event.stream)
  have ptr28 : m28.regs.get? .x7 = some (c.dest) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have site28 : c.output (c.dest+24) := ⟨hit,fit,(.inr (.inr (.inr (.inr rfl))))⟩
  have ok28 : c.writable (c.dest+24) := .inr site28
  let m29 := storeAdvanced p c.base 28 m28 (c.dest+24) (0#64)
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (word:=0#64) (ptr:=c.dest) (a:=c.dest+24) e
    (.Regidx 0) (.Regidx 7) 24 rfl ok28 (alignWrite e ok28) rfl
    (reg7 _ _ ((prepare_read (by decide)).trans ptr28))
    (show (rX_bits (.Regidx 0)).run (prepared c.base 28 m28) = .ok 0#64 _ from rfl) rfl
  have r28 : Recorded c (event c.base 28 (some (c.dest+24,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x7).map (fun y => (y + (24#64),8))) = _
    rw [ptr28]; rfl
  have eq29 := storeEq eq28 (c.dest+24) (0#64) p
  have ch29 : Delta p c.edits (spills c p s) m29 := actionWrite e site28 ch28 (0#64)
  have sp : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have x : m29.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have y : m29.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have z : m29.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have mem : m29.mem = (pending c p s).mem := by
    rw [pending,notify,if_neg fit]
    exact eq29
  have delta : Delta p c.edits (spills c p s) m29 := ch29
  obtain ⟨r29,done⟩ := dispatch e hit l29 sp x y z mem delta
  rw [path]
  exact ⟨_,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (.done _)))))))))))))))))))))))))))))),done⟩

end Libp2p.QuicStreamReset.RISCV64
