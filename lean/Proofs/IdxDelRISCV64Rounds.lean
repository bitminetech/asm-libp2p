import Proofs.IdxDelRISCV64Bytes
noncomputable section
namespace Libp2p.IdxDel.RISCV64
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




open Room.RISCV64 (borrow)
open IdxAdd (incoming incoming_word reduceStep reduce_word reduce reduced_lt)

private theorem subtract_mask (v d : Address) :
    v - ((borrow v d - 1#64) &&& d) = if d.toNat ≤ v.toNat then v - d else v := by
  unfold borrow
  by_cases h : v < d
  · rw [if_pos h, if_neg (Nat.not_le.mpr h)]
    change v - ((1#64 - 1#64) &&& d) = v
    simp
  · rw [if_neg h, if_pos (Nat.le_of_not_lt h)]
    change v - (BitVec.allOnes 64 &&& d) = v - d
    rw [BitVec.allOnes_and]

private theorem combine (x : Address) (r : Nat) :
    (BitVec.ofNat 64 r + BitVec.ofNat 64 r) + (x >>> (63 : Nat)) = BitVec.ofNat 64 (incoming x r) := by
  rw [← incoming_word, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_comm]
  have double (a : Address) : a + a = a * 2#64 := by
    change a + a = a * (1#64 + 1#64)
    rw [BitVec.mul_add, BitVec.mul_one]
  rw [double]
  rfl


theorem stepRound (e : Boundary c p s) {h acc : Word} {j : Option Word} {x : Entry}
    {rem n : Nat} (inv : Reducing c p s t h j x acc rem (n+1))
    (bound : rem < c.q.slots) (left : n < 64) :
    ∃ u, Segment c.base c.caller t (roundTrace c.base) u ∧
      Reducing c p s u h j x (acc+acc) (reduceStep c.q.slots acc rem) n ∧ u.mem = t.mem := by
  obtain ⟨fr,num,res,count,accum⟩ := inv
  rw [if_neg (Nat.succ_ne_zero n)] at fr
  let value := word (incoming acc rem)
  let d := word c.q.slots
  let mask := (borrow value d - 1#64) &&& d
  have reduced : value - mask = word (reduceStep c.q.slots acc rem) := by
    rw [show value - mask = _ from subtract_mask value d]
    exact reduce_word acc bound e.valid.upper
  have dec (w : Word) : w + sign_extend (m:=64) (-1 : BitVec 12) = w - 1#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  have down : word (n+1) + sign_extend (m:=64) (-1 : BitVec 12) = word n := by
    change word (n+1) + -1#64 = _
    rw [← BitVec.sub_eq_add_neg,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  let t0 := t
  have l0 := fr.live
  let m29 := prepared c.base 29 t0
  have ex29 := IdxAdd.RISCV64.execute_srli m29 _ (.Regidx 28) (.Regidx 29) _ (reg28 m29 _ ((prepare_read (by decide)).trans accum)) (put29 m29 _)
  let t1 := advanceRegister c.base 29 t0 .x29 (acc >>> (63 : Nat))
  obtain ⟨h29,l1⟩ := l0.writeReg (j:=30) e .x29 (acc >>> (63 : Nat)) rfl (by decide) rfl ex29
  have edge29 : Recorded c (event c.base 29) t0 t1 := h29.recorded rfl
  let m30 := prepared c.base 30 t1
  have r28at1 : t1.regs.get? .x28 = some (acc) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact accum
  have ex30 := Observed.RISCV64.execute_add m30 _ (.Regidx 28) (.Regidx 28) (.Regidx 28) _ _ (reg28 m30 _ ((prepare_read (by decide)).trans r28at1)) (reg28 m30 _ ((prepare_read (by decide)).trans r28at1)) (put28 m30 _)
  let t2 := advanceRegister c.base 30 t1 .x28 (acc+acc)
  obtain ⟨h30,l2⟩ := l1.writeReg (j:=31) e .x28 (acc+acc) rfl (by decide) rfl ex30
  have edge30 : Recorded c (event c.base 30) t1 t2 := h30.recorded rfl
  let m31 := prepared c.base 31 t2
  have r6at2 : t2.regs.get? .x6 = some (word rem) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact res
  have ex31 := Observed.RISCV64.execute_add m31 _ (.Regidx 6) (.Regidx 6) (.Regidx 6) _ _ (reg6 m31 _ ((prepare_read (by decide)).trans r6at2)) (reg6 m31 _ ((prepare_read (by decide)).trans r6at2)) (put6 m31 _)
  let t3 := advanceRegister c.base 31 t2 .x6 (word rem + word rem)
  obtain ⟨h31,l3⟩ := l2.writeReg (j:=32) e .x6 (word rem + word rem) rfl (by decide) rfl ex31
  have edge31 : Recorded c (event c.base 31) t2 t3 := h31.recorded rfl
  let m32 := prepared c.base 32 t3
  have r6at3 : t3.regs.get? .x6 = some (word rem + word rem) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r29at3 : t3.regs.get? .x29 = some (acc >>> (63 : Nat)) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex32 := Observed.RISCV64.execute_add m32 _ (.Regidx 29) (.Regidx 6) (.Regidx 6) _ _ (reg6 m32 _ ((prepare_read (by decide)).trans r6at3)) (reg29 m32 _ ((prepare_read (by decide)).trans r29at3)) (put6 m32 _)
  erw [combine acc rem] at ex32
  let t4 := advanceRegister c.base 32 t3 .x6 (value)
  obtain ⟨h32,l4⟩ := l3.writeReg (j:=33) e .x6 (value) rfl (by decide) rfl ex32
  have edge32 : Recorded c (event c.base 32) t3 t4 := h32.recorded rfl
  let m33 := prepared c.base 33 t4
  have r6at4 : t4.regs.get? .x6 = some (value) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r13at4 : t4.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have ex33 := Room.RISCV64.execute_sltu m33 _ (.Regidx 6) (.Regidx 13) (.Regidx 29) _ _ (reg6 m33 _ ((prepare_read (by decide)).trans r6at4)) (reg13 m33 _ ((prepare_read (by decide)).trans r13at4)) (put29 m33 _)
  let t5 := advanceRegister c.base 33 t4 .x29 (borrow value d)
  obtain ⟨h33,l5⟩ := l4.writeReg (j:=34) e .x29 (borrow value d) rfl (by decide) rfl ex33
  have edge33 : Recorded c (event c.base 33) t4 t5 := h33.recorded rfl
  let m34 := prepared c.base 34 t5
  have r29at5 : t5.regs.get? .x29 = some (borrow value d) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex34 := Observed.RISCV64.execute_addi m34 _ (.Regidx 29) (.Regidx 29) (-1) _ (reg29 m34 _ ((prepare_read (by decide)).trans r29at5)) (put29 m34 _)
  erw [dec] at ex34
  let t6 := advanceRegister c.base 34 t5 .x29 (borrow value d - 1#64)
  obtain ⟨h34,l6⟩ := l5.writeReg (j:=35) e .x29 (borrow value d - 1#64) rfl (by decide) rfl ex34
  have edge34 : Recorded c (event c.base 34) t5 t6 := h34.recorded rfl
  let m35 := prepared c.base 35 t6
  have r29at6 : t6.regs.get? .x29 = some (borrow value d - 1#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r13at6 : t6.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact r13at4
  have ex35 := Room.RISCV64.execute_and m35 _ (.Regidx 29) (.Regidx 13) (.Regidx 29) _ _ (reg29 m35 _ ((prepare_read (by decide)).trans r29at6)) (reg13 m35 _ ((prepare_read (by decide)).trans r13at6)) (put29 m35 _)
  let t7 := advanceRegister c.base 35 t6 .x29 (mask)
  obtain ⟨h35,l7⟩ := l6.writeReg (j:=36) e .x29 (mask) rfl (by decide) rfl ex35
  have edge35 : Recorded c (event c.base 35) t6 t7 := h35.recorded rfl
  let m36 := prepared c.base 36 t7
  have r6at7 : t7.regs.get? .x6 = some (value) := by
    simp (disch := decide) only [t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact r6at4
  have r29at7 : t7.regs.get? .x29 = some (mask) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex36 := Observed.RISCV64.execute_sub m36 _ (.Regidx 29) (.Regidx 6) (.Regidx 6) _ _ (reg6 m36 _ ((prepare_read (by decide)).trans r6at7)) (reg29 m36 _ ((prepare_read (by decide)).trans r29at7)) (put6 m36 _)
  erw [reduced] at ex36
  let t8 := advanceRegister c.base 36 t7 .x6 (word (reduceStep c.q.slots acc rem))
  obtain ⟨h36,l8⟩ := l7.writeReg (j:=37) e .x6 (word (reduceStep c.q.slots acc rem)) rfl (by decide) rfl ex36
  have edge36 : Recorded c (event c.base 36) t7 t8 := h36.recorded rfl
  let m37 := prepared c.base 37 t8
  have r7at8 : t8.regs.get? .x7 = some (word (n+1)) := by
    simp (disch := decide) only [t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact count
  have ex37 := Observed.RISCV64.execute_addi m37 _ (.Regidx 7) (.Regidx 7) (-1) _ (reg7 m37 _ ((prepare_read (by decide)).trans r7at8)) (put7 m37 _)
  erw [down] at ex37
  let t9 := advanceRegister c.base 37 t8 .x7 (word n)
  obtain ⟨h37,l9⟩ := l8.writeReg (j:=38) e .x7 (word n) rfl (by decide) rfl ex37
  have edge37 : Recorded c (event c.base 37) t8 t9 := h37.recorded rfl
  have r10at9 : t9.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at9 : t9.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at9 : t9.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t9,t8,t7,advance_other,proceeded,redirected,store_other]
    exact r13at6
  have r14at9 : t9.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at9 : t9.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at9 : t9.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at9 : t9.regs.get? .x17 = j := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at9 : t9.regs.get? .x5 = some (word x.index) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact num
  have r6at9 : t9.regs.get? .x6 = some (word (reduceStep c.q.slots acc rem)) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r7at9 : t9.regs.get? .x7 = some (word n) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r28at9 : t9.regs.get? .x28 = some (acc+acc) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have ex38 := branch38 e l9 r7at9
  dsimp only at ex38
  unfold Reducing
  by_cases last : n = 0
  · rw [if_pos last]
    have test : ¬ word n ≠ 0 := by rw [last]; exact fun h => h rfl
    erw [if_neg test] at ex38
    let u := proceed c.base 38 t9
    obtain ⟨h38,l10⟩ := l9.fall (j:=39) e rfl ex38
    have edge38 : Recorded c (event c.base 38) t9 u := h38.recorded rfl
    refine ⟨u,edge29 (edge30 (edge31 (edge32 (edge33 (edge34 (edge35 (edge36 (edge37 (edge38 (.done _)))))))))),⟨⟨l10,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,rfl⟩
    all_goals simp (disch := decide) only [u,proceeded,redirected,r10at9,r12at9,r13at9,r14at9,r15at9,r16at9,r17at9,r5at9,r6at9,r7at9,r28at9]
  · rw [if_neg last]
    have test : word n ≠ 0 := fun h => last ((word_eq (i:=n) (j:=0) (by omega) (by decide)).mp h)
    erw [if_pos test] at ex38
    let u := redirect c.base 38 29 t9
    obtain ⟨h38,l10⟩ := l9.taken (j:=29) e ex38
    have edge38 : Recorded c (event c.base 38) t9 u := h38.recorded rfl
    refine ⟨u,edge29 (edge30 (edge31 (edge32 (edge33 (edge34 (edge35 (edge36 (edge37 (edge38 (.done _)))))))))),⟨⟨l10,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,rfl⟩
    all_goals simp (disch := decide) only [u,proceeded,redirected,r10at9,r12at9,r13at9,r14at9,r15at9,r16at9,r17at9,r5at9,r6at9,r7at9,r28at9]

end Libp2p.IdxDel.RISCV64
