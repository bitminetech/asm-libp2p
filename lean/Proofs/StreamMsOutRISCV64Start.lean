import Proofs.StreamMsOutRISCV64Stack
noncomputable section
namespace Libp2p.StreamMsOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

theorem first (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (firstTrace c) t ∧ Stable p s t ∧ EncodeArgs c p s t := by
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-192)
    ((prepare_read (by decide)).trans e.stack)
  have adjust : c.stack + (-192 : BitVec 12).signExtend 64 = c.frame := by rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 (c.frame)
  obtain ⟨h0,l1⟩ := l0.writeReg (j:=1) e .x2 (c.frame) rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := h0.recorded rfl
  have link : m1.regs.get? .x1 = some c.caller :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans e.returnPtr
  have p1 : m1.regs.get? .x2 = some (c.frame) := advance_known _ _ _ _ _ (by decide)
  have ok1 : c.writable (c.frame+8) := .inl rfl
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+8) (c.caller)
  obtain ⟨h1,st2⟩ := l1.store (ptr:=c.frame) (a:=c.frame+8) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 8 rfl ok1 (e.access _ (.inr ok1)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1)) (read_x1 _ _ ((prepare_read (by decide)).trans link))
  have l2 : Live c p s m2 2 :=
    ⟨st2,(savedFrame e).loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 1 2 rfl))⟩
  have r1 : Recorded c (event c.base 1 (some (c.frame+8,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p1]; rfl

  have f2 : Frame p c.localBytes s m2 := (savedFrame e).change rfl
  have rd := (f2.wordEq e.keyApart).trans e.data.1
  have p2 : m2.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [m2,m1,advance_other,store_other,advance_known,e.inputPtr]
  have ok2 : c.readable (c.key) 8 := ⟨rfl,(.inr (.inl rfl))⟩
  let m3 := advanceRegister c.base 2 m2 .x5 (word c.q.stream)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.key) (a:=c.key) (word:=word c.q.stream) e
    (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ok2 (e.access _ (.inl ok2)).1 (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans p2)) rd put5 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.key,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun x => (x + (0#64),8))) = _
    rw [p2]; simp only [Option.map_some,BitVec.add_zero]
  have v3 : m3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,store_other,advance_known,e.statePtr]
  have p3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,store_other,advance_known]
  have ok3 : c.writable (c.frame+16) := (.inr (.inl rfl))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+16) (c.state)
  obtain ⟨h3,st4⟩ := l3.store (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 10) (.Regidx 2) 16 rfl ok3 (e.access _ (.inr ok3)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3)) (reg10 _ _ ((prepare_read (by decide)).trans v3))
  have f4 : Frame p c.localBytes s m4 :=
    f2.trans (stackFrame (v:=c.state) e ok3 m3)
  have l4 : Live c p s m4 4 :=
    ⟨st4,f4.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 3 4 rfl))⟩
  have r3 : Recorded c (event c.base 3 (some (c.frame+16,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [p3]; rfl
  have v4 : m4.regs.get? .x5 = some (word c.q.stream) := by
    simp (disch := decide) only [m4,m3,advance_other,store_other,advance_known]
  have p4 : m4.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m4,advance_other,store_other,advance_known,p3]
  have ok4 : c.writable (c.frame+24) := (.inr (.inr (.inl rfl)))
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+24) (word c.q.stream)
  obtain ⟨h4,st5⟩ := l4.store (ptr:=c.frame) (a:=c.frame+24) (word:=word c.q.stream) e
    (.Regidx 5) (.Regidx 2) 24 rfl ok4 (e.access _ (.inr ok4)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p4)) (reg5 _ _ ((prepare_read (by decide)).trans v4))
  have f5 : Frame p c.localBytes s m5 :=
    f4.trans (stackFrame (v:=word c.q.stream) e ok4 m4)
  have l5 : Live c p s m5 5 :=
    ⟨st5,f5.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 4 5 rfl))⟩
  have r4 : Recorded c (event c.base 4 (some (c.frame+24,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [p4]; rfl
  have p5 : m5.regs.get? .x11 = some (c.key) := by
    simp (disch := decide) only [m5,m4,m3,advance_other,store_other,advance_known,p2]
  have ok5 : c.readable (c.key+8) 8 := ⟨rfl,(.inr (.inr rfl))⟩
  let m6 := advanceRegister c.base 5 m5 .x5 (word c.q.bytes.length)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.key) (a:=c.key+8) (word:=word c.q.bytes.length) e
    (.Regidx 11) (.Regidx 5) 8 .x5 id rfl ok5 (e.access _ (.inl ok5)).1 rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p5)) ((f5.wordEq e.entryApart).trans e.data.2) put5 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.key+8,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x11).map (fun x => (x + (8#64),8))) = _
    rw [p5]; rfl
  have v6 : m6.regs.get? .x5 = some (word c.q.bytes.length) := advance_known _ _ _ _ _ (by decide)
  have p6 : m6.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m6,m5,advance_other,store_other,advance_known,p4]
  have ok6 : c.writable (c.frame+32) := (.inr (.inr (.inr (.inl rfl))))
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+32) (word c.q.bytes.length)
  obtain ⟨h6,st7⟩ := l6.store (ptr:=c.frame) (a:=c.frame+32) (word:=word c.q.bytes.length) e
    (.Regidx 5) (.Regidx 2) 32 rfl ok6 (e.access _ (.inr ok6)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p6)) (reg5 _ _ ((prepare_read (by decide)).trans v6))
  have f7 : Frame p c.localBytes s m7 :=
    f5.trans (stackFrame (v:=word c.q.bytes.length) e ok6 m6)
  have l7 : Live c p s m7 7 :=
    ⟨st7,f7.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 6 7 rfl))⟩
  have r6 : Recorded c (event c.base 6 (some (c.frame+32,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun x => (x + 32#64,8))) = _
    rw [p6]; rfl
  have p7 : m7.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m7,advance_other,store_other,advance_known,p6]
  have ok7 : c.writable (c.frame+40) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+40) (0)
  obtain ⟨h7,st8⟩ := l7.store (ptr:=c.frame) (a:=c.frame+40) (word:=0) e
    (.Regidx 0) (.Regidx 2) 40 rfl ok7 (e.access _ (.inr ok7)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7)) rfl
  have f8 : Frame p c.localBytes s m8 :=
    f7.trans (stackFrame (v:=0) e ok7 m7)
  have l8 : Live c p s m8 8 :=
    ⟨st8,f8.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 7 8 rfl))⟩
  have r7 : Recorded c (event c.base 7 (some (c.frame+40,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun x => (x + 40#64,8))) = _
    rw [p7]; rfl
  have a8 : m8.regs.get? .x12 = some c.src := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,store_other,advance_known,e.source]
  have add8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _
    (.Regidx 12) (.Regidx 11) (0) (c.src) (reg12 _ _ ((prepare_read (by decide)).trans a8)) (put11 _ _)
  change (execute_ITYPE 0 (.Regidx 12) (.Regidx 11) .ADDI).run _ =
    .ok _ (put _ .x11 (c.src+0#64)) at add8
  rw [BitVec.add_zero] at add8
  let m9 := advanceRegister c.base 8 m8 .x11 (c.src)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x11 (c.src) rfl (by decide) rfl add8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have a9 : m9.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m9,m8,advance_other,store_other,advance_known,p7]
  have add9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _
    (.Regidx 2) (.Regidx 10) (32) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a9)) (put10 _ _)
  let m10 := advanceRegister c.base 9 m9 .x10 (c.frame+32)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x10 (c.frame+32) rfl (by decide) rfl add9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have a10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,m8,advance_other,store_other,advance_known,p7]
  have add10 := Observed.RISCV64.execute_addi (prepared c.base 10 m10) _
    (.Regidx 2) (.Regidx 12) (48) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a10)) (put12 _ _)
  let m11 := advanceRegister c.base 10 m10 .x12 (c.frame+48)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x12 (c.frame+48) rfl (by decide) rfl add10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have next : sequentialTarget c.base 11 = (c.base+48) := by
    change c.base + 44#64 + 4#64 = c.base + 48#64
    rw [BitVec.add_assoc]; rfl
  have dest : sitePC c.base 11 + (-7916#21).signExtend 64 = c.codec := by
    change c.base + 44#64 + (-7916#64) = c.base - 7872#64
    bv_omega
  let final := jumped c.base 11 m11 (c.base+48) c.codec
  obtain ⟨h13,st,pc,lr⟩ := l11.call e (-7916) _ _ rfl next dest e.codecEven
  have r11 : Recorded c (event c.base 11) m11 final := h13.recorded rfl
  have mem : final.mem = (spill c p s).mem := rfl
  obtain ⟨_,_,_,lo,hi⟩ := spillWords e mem
  refine ⟨final, r0 ( r1 ( r2 ( r3 ( r4 ( r5 ( r6 ( r7 ( r8 ( r9 ( r10 ( r11 ( .done _)))))))))))),st,pc,lr,?_,?_,?_,?_,mem,lo,hi⟩
  all_goals simp (disch := decide) only [final,m11,m10,m9,advance_known,jumped_read,advance_other,a10,Call.buf]
end Libp2p.StreamMsOut.RISCV64
