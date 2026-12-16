import Proofs.StreamAbortRISCV64Transfer
noncomputable section
namespace Libp2p.StreamAbort.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem spillChange (e : Boundary c p s) :
    Delta p c.localMem.Contains s (spills c p s) :=
  Delta.word e (Delta.refl _ _ _) (.inl rfl)
    (fun j hj => region_contains_offset _ e.frameValid _ (show j < 16 by omega)) _

theorem readField (e : Boundary c p s) {a : Address} (h : c.field a) :
    loadWord p (spills c p s) a = loadWord p s a := by
  apply mapped_equal
  intro i hi
  exact (spillChange e).view (e.fieldApart _ h i hi)

structure Args (c : Call) (p : Mapping) (s t : Machine) : Prop where
  live : Live c p s t (if c.q.kind ≠ 3 then 21 else 14)
  mem : t.mem = (spills c p s).mem
  x2 : t.regs.get? .x2 = some (c.frame)
  x10 : t.regs.get? .x10 = some (c.state)
  x11 : t.regs.get? .x11 = some (c.request)
  x12 : t.regs.get? .x12 = some (c.actions)
  x13 : t.regs.get? .x13 = some (c.state+slot c.q)
  x14 : t.regs.get? .x14 = some (flags c.q)
  x15 : t.regs.get? .x15 = some (c.q.kind)
  x16 : t.regs.get? .x16 = some (room c.q)
  x17 : t.regs.get? .x17 = some (c.dest)
  x5 : t.regs.get? .x5 = some (count c.q)
  x6 : t.regs.get? .x6 = some (3#64)

theorem start (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (initial c) u ∧ Args c p s u := by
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
  have ptr2 : m2.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ok2 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read2 : loadWord p m2 (c.request) = slot c.q := by
    have eq2 : m2.mem = (spills c p s).mem := rfl
    rw [sameRead p eq2,readField e (.inl rfl : c.field (c.request))]
    exact e.inputs.1
  let m3 := advanceRegister c.base 2 m2 .x13 (slot c.q)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.request) (a:=c.request) (word:=slot c.q) e
    (.Regidx 11) (.Regidx 13) 0 .x13 id rfl ok2 (alignRead e ok2) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr2))
    read2 put13 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.request,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr2]; simp
  have lhs3 : m3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs3 : m3.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 3 m3) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs3)) (reg13 _ _ ((prepare_read (by decide)).trans rhs3)) (put13 _ _)
  let m4 := advanceRegister c.base 3 m3 .x13 (c.state+slot c.q)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x13 (c.state+slot c.q) rfl (by decide) rfl ex3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have ptr4 : m4.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ok4 : c.readable (c.state+slot c.q+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read4 : loadWord p m4 (c.state+slot c.q+24) = flags c.q := by
    have eq4 : m4.mem = (spills c p s).mem := rfl
    rw [sameRead p eq4,readField e (.inr (.inr (.inr (.inl rfl))) : c.field (c.state+slot c.q+24))]
    exact e.inputs.2.2.2.1
  let m5 := advanceRegister c.base 4 m4 .x14 (flags c.q)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+24) (word:=flags c.q) e
    (.Regidx 13) (.Regidx 14) 24 .x14 id rfl ok4 (alignRead e ok4) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr4))
    read4 put14 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.state+slot c.q+24,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x13).map (fun y => (y + (24#64),8))) = _
    rw [ptr4]; rfl
  have ptr5 : m5.regs.get? .x13 = some (c.state+slot c.q) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ok5 : c.readable (c.state+slot c.q+32) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have read5 : loadWord p m5 (c.state+slot c.q+32) = c.q.kind := by
    have eq5 : m5.mem = (spills c p s).mem := rfl
    rw [sameRead p eq5,readField e (.inr (.inr (.inr (.inr (.inl rfl)))) : c.field (c.state+slot c.q+32))]
    exact e.inputs.2.2.2.2.1
  let m6 := advanceRegister c.base 5 m5 .x15 (c.q.kind)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.state+slot c.q) (a:=c.state+slot c.q+32) (word:=c.q.kind) e
    (.Regidx 13) (.Regidx 15) 32 .x15 id rfl ok5 (alignRead e ok5) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr5))
    read5 put15 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.state+slot c.q+32,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x13).map (fun y => (y + (32#64),8))) = _
    rw [ptr5]; rfl
  have ptr6 : m6.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ok6 : c.readable (c.actions) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩
  have read6 : loadWord p m6 (c.actions) = extent c.q := by
    have eq6 : m6.mem = (spills c p s).mem := rfl
    rw [sameRead p eq6,readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.field (c.actions))]
    exact e.inputs.2.2.2.2.2.2.2.1
  let m7 := advanceRegister c.base 6 m6 .x16 (extent c.q)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.actions) (a:=c.actions) (word:=extent c.q) e
    (.Regidx 12) (.Regidx 16) 0 .x16 id rfl ok6 (alignRead e ok6) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put16 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.actions,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr6]; simp
  have ptr7 : m7.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ok7 : c.readable (c.actions+8) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩
  have read7 : loadWord p m7 (c.actions+8) = offset c.q := by
    have eq7 : m7.mem = (spills c p s).mem := rfl
    rw [sameRead p eq7,readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.field (c.actions+8))]
    exact e.inputs.2.2.2.2.2.2.2.2.1
  let m8 := advanceRegister c.base 7 m7 .x17 (offset c.q)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.actions) (a:=c.actions+8) (word:=offset c.q) e
    (.Regidx 12) (.Regidx 17) 8 .x17 id rfl ok7 (alignRead e ok7) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr7))
    read7 put17 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.actions+8,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x12).map (fun y => (y + (8#64),8))) = _
    rw [ptr7]; rfl
  have ptr8 : m8.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ok8 : c.readable (c.actions+16) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))))⟩
  have read8 : loadWord p m8 (c.actions+16) = count c.q := by
    have eq8 : m8.mem = (spills c p s).mem := rfl
    rw [sameRead p eq8,readField e (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.field (c.actions+16))]
    exact e.inputs.2.2.2.2.2.2.2.2.2.1
  let m9 := advanceRegister c.base 8 m8 .x5 (count c.q)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.actions) (a:=c.actions+16) (word:=count c.q) e
    (.Regidx 12) (.Regidx 5) 16 .x5 id rfl ok8 (alignRead e ok8) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put5 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.actions+16,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x12).map (fun y => (y + (16#64),8))) = _
    rw [ptr8]; rfl
  have lhs9 : m9.regs.get? .x17 = some (offset c.q) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs9 : m9.regs.get? .x5 = some (count c.q) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ex9 := Observed.RISCV64.execute_add (prepared c.base 9 m9) _ (.Regidx 5) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans lhs9)) (reg5 _ _ ((prepare_read (by decide)).trans rhs9)) (put17 _ _)
  let m10 := advanceRegister c.base 9 m9 .x17 (cursor c.q)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x17 (cursor c.q) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have lhs10 : m10.regs.get? .x16 = some (extent c.q) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs10 : m10.regs.get? .x17 = some (cursor c.q) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ex10 := Observed.RISCV64.execute_sub (prepared c.base 10 m10) _ (.Regidx 17) (.Regidx 16) (.Regidx 16) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans lhs10)) (reg17 _ _ ((prepare_read (by decide)).trans rhs10)) (put16 _ _)
  let m11 := advanceRegister c.base 10 m10 .x16 (room c.q)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x16 (room c.q) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have lhs11 : m11.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs11 : m11.regs.get? .x17 = some (cursor c.q) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  have ex11 := Observed.RISCV64.execute_add (prepared c.base 11 m11) _ (.Regidx 17) (.Regidx 12) (.Regidx 17) _ _
    (reg12 _ _ ((prepare_read (by decide)).trans lhs11)) (reg17 _ _ ((prepare_read (by decide)).trans rhs11)) (put17 _ _)
  let m12 := advanceRegister c.base 11 m11 .x17 (c.dest)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x17 (c.dest) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have ex12 := Observed.RISCV64.execute_addi (prepared c.base 12 m12) _ (.Regidx 0) (.Regidx 6) 3 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 12 m12) = .ok 0#64 _ from rfl) (put6 _ _)
  let m13 := advanceRegister c.base 12 m12 .x6 (3#64)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x6 (3#64) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have val : m13.regs.get? .x15 = some c.q.kind := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]
  let u := go c.base 13 21 m13 (c.q.kind ≠ 3)
  obtain ⟨edge,l⟩ := l13.choose (j:=21) (k:=14) e rfl (c.q.kind ≠ 3)
    (branch13 e l13 val (advance_known _ _ _ _ _ (by decide)))
  have r13 : Recorded c (event c.base 13) m13 u := edge.recorded rfl
  have eq13 : m13.mem = (spills c p s).mem := rfl
  refine ⟨u,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (.done _)))))))))))))),⟨l,(go_mem _ _ _ _ _).trans eq13,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [u,go_other,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterCheck_other,e.statePtr,e.requestPtr,e.actionPtr]

end Libp2p.StreamAbort.RISCV64
