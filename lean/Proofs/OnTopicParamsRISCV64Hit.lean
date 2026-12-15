import Proofs.OnTopicParamsScanRISCV64Call
import Proofs.StreamResetRISCV64Trailer
import Proofs.OnTopicParamsRISCV64Ready
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem hit (e : Boundary c p s) (l : Live c p s t 0)
    (d : OnTopicParamsSearch.RISCV64.Found s t c.state c.key c.out c.q.toRequest (search c.q))
    (test : search c.q ≠ sentinel) :
    let i := (search c.q).toNat
    ∃ u, Segment c.base c.caller t (startTrace c ++ updateTrace c (c.row i)) u ∧
      Copy c p s u i 38 20 ∧
      u.mem = (storeWord p s (c.row i+8) (c.q.flags i ||| 2)).mem := by
  let i := (search c.q).toNat
  have test1 := test
  obtain ⟨hi,ptr,src⟩ := d.present test
  have flagAt : mappedBytes (p.view t) (c.row i+8) 8 = c.q.flags i :=
    (congrFun (sameRead p d.mem) _).trans (e.flags i hi)
  have back : c.key+8+(-8#64) = c.key := by bv_omega
  let t0 := t
  have l0 := l
  let m0 := prepared c.base 0 t0
  have ex0 := Observed.RISCV64.execute_addi m0 _ (.Regidx 0) (.Regidx 5) (-1) 0 rfl (put5 m0 _)
  let t1 := advanceRegister c.base 0 t0 .x5 (sentinel)
  obtain ⟨h0,l1⟩ := l0.writeReg (j:=1) e .x5 (sentinel) rfl (by decide) rfl ex0
  have edge0 : Recorded c (event c.base 0) t0 t1 := h0.recorded rfl
  have r17at1 : t1.regs.get? .x17 = some (search c.q) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact d.result
  have r5at1 : t1.regs.get? .x5 = some (sentinel) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex1 := branch1 e l1 r17at1 r5at1
  dsimp only at ex1
  erw [if_pos test1] at ex1
  let t2 := redirect c.base 1 27 t1
  obtain ⟨h1,l2⟩ := l1.taken (j:=27) e ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have r13at2 : t2.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact ptr
  have ok27 : c.readable (c.row i+8) 8 := ⟨rfl,.inl ⟨i,hi,.inr rfl⟩⟩
  let t3 := advanceRegister c.base 27 t2 .x5 (c.q.flags i)
  obtain ⟨h27,l3⟩ := l2.load (j:=28) (ptr:=c.row i) (a:=c.row i+8) (word:=c.q.flags i) e
    (.Regidx 13) (.Regidx 5) 8 .x5 id rfl ok27 (e.alignedRead _ ok27) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans r13at2)) flagAt put5 rfl (by decide) rfl
  have edge27 : Recorded c (event c.base 27 (some (c.row i+8,8))) t2 t3 := by
    apply h27.recorded
    change event c.base 27 ((t2.regs.get? .x13).map (fun x => (x + (8#64),8))) = _
    rw [r13at2];rfl
  let m28 := prepared c.base 28 t3
  have r5at3 : t3.regs.get? .x5 = some (c.q.flags i) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex28 := StreamReset.RISCV64.execute_ori m28 _ (.Regidx 5) (.Regidx 5) 2 _ (reg5 m28 _ ((prepare_read (by decide)).trans r5at3)) (put5 m28 _)
  let t4 := advanceRegister c.base 28 t3 .x5 (c.q.flags i ||| 2)
  obtain ⟨h28,l4⟩ := l3.writeReg (j:=29) e .x5 (c.q.flags i ||| 2) rfl (by decide) rfl ex28
  have edge28 : Recorded c (event c.base 28) t3 t4 := h28.recorded rfl
  have r13at4 : t4.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t4,t3,advance_other,proceeded,redirected,store_other]
    exact r13at2
  have r5at4 : t4.regs.get? .x5 = some (c.q.flags i ||| 2) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ok29 : c.writable (c.row i+8) := .inr ⟨i,hi,.inr (.inl rfl)⟩
  let t5 := storeAdvanced p c.base 29 t4 (c.row i+8) (c.q.flags i ||| 2)
  obtain ⟨h29,l5⟩ := l4.store (j:=30) (ptr:=c.row i) (a:=c.row i+8) (word:=c.q.flags i ||| 2) e
    (.Regidx 5) (.Regidx 13) 8 rfl ok29 (e.alignedWrite _ ok29) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans r13at4)) (reg5 _ _ ((prepare_read (by decide)).trans r5at4)) rfl
  have frozen29 : SameOn p t4 t5 c.arg :=
    patchAway e ok29 (c.q.flags i ||| 2) _ (fun _ hx => .inr (.inl hx))
  have edge29 : Recorded c (event c.base 29 (some (c.row i+8,8))) t4 t5 := by
    apply h29.recorded
    change event c.base 29 ((t4.regs.get? .x13).map (fun x => (x + (8#64),8))) = _
    rw [r13at4];rfl
  let m30 := prepared c.base 30 t5
  have r13at5 : t5.regs.get? .x13 = some (c.row i) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact r13at4
  have ex30 := Observed.RISCV64.execute_addi m30 _ (.Regidx 13) (.Regidx 13) (16) _ (reg13 m30 _ ((prepare_read (by decide)).trans r13at5)) (put13 m30 _)
  let t6 := advanceRegister c.base 30 t5 .x13 (c.row i+16)
  obtain ⟨h30,l6⟩ := l5.writeReg (j:=31) e .x13 (c.row i+16) rfl (by decide) rfl ex30
  have edge30 : Recorded c (event c.base 30) t5 t6 := h30.recorded rfl
  let m31 := prepared c.base 31 t6
  have r16at6 : t6.regs.get? .x16 = some (c.key+8) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact src
  have ex31 := Observed.RISCV64.execute_addi m31 _ (.Regidx 16) (.Regidx 16) (-8) _ (reg16 m31 _ ((prepare_read (by decide)).trans r16at6)) (put16 m31 _)
  erw [back] at ex31
  let t7 := advanceRegister c.base 31 t6 .x16 (c.key)
  obtain ⟨h31,l7⟩ := l6.writeReg (j:=32) e .x16 (c.key) rfl (by decide) rfl ex31
  have edge31 : Recorded c (event c.base 31) t6 t7 := h31.recorded rfl
  let m32 := prepared c.base 32 t7
  have ex32 := Observed.RISCV64.execute_addi m32 _ (.Regidx 0) (.Regidx 5) (304) 0 rfl (put5 m32 _)
  let t8 := advanceRegister c.base 32 t7 .x5 (displacement 38)
  obtain ⟨h32,l8⟩ := l7.writeReg (j:=33) e .x5 (displacement 38) rfl (by decide) rfl ex32
  have edge32 : Recorded c (event c.base 32) t7 t8 := h32.recorded rfl
  let t9 := redirect c.base 33 19 t8
  obtain ⟨h33,l9⟩ := l8.taken (j:=19) e (jump33 e l8)
  have edge33 : Recorded c (event c.base 33) t8 t9 := h33.recorded rfl
  let m19 := prepared c.base 19 t9
  have ex19 := Observed.RISCV64.execute_addi m19 _ (.Regidx 0) (.Regidx 6) (440) 0 rfl (put6 m19 _)
  let t10 := advanceRegister c.base 19 t9 .x6 (440#64)
  obtain ⟨h19,l10⟩ := l9.writeReg (j:=20) e .x6 (440#64) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t9 t10 := h19.recorded rfl
  have r13at10 : t10.regs.get? .x13 = some (c.row i+16) := by
    simp (disch := decide) only [t10,t9,t8,t7,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r16at10 : t10.regs.get? .x16 = some (c.key) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r12at10 : t10.regs.get? .x12 = some (c.out) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact d.outAt
  have r17at10 : t10.regs.get? .x17 = some (search c.q) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r17at1
  have r5at10 : t10.regs.get? .x5 = some (displacement 38) := by
    simp (disch := decide) only [t10,t9,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r6at10 : t10.regs.get? .x6 = some (440#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t10,?_,⟨l10,r13at10,r16at10,r12at10,by simpa [i,word] using r17at10,r5at10,r6at10,?_⟩,?_⟩
  · exact edge0 (edge1 (edge27 (edge28 (edge29 (edge30 (edge31 (edge32 (edge33 (edge19 (.done _))))))))))
  · intro x hx
    refine (frozen29 x hx).trans ?_
    change (t.mem[(p.physical x).toNat]?).getD 0 = (s.mem[(p.physical x).toNat]?).getD 0
    rw [d.mem]
  · exact storeEq d.mem (c.row i+8) (c.q.flags i ||| 2) p

end Libp2p.OnTopicParams.RISCV64
