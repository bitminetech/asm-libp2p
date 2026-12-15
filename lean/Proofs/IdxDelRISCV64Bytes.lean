import Proofs.IdxDelRISCV64Frame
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




theorem mixByte (e : Boundary c p s) {x : Entry} {h ptr acc : Word} {j : Option Word}
    {v : UInt8} {n : Nat} (hn : n < 32)
    (data21 : (p.view t).byteAt ptr = v.toBitVec) (ok21 : c.readable ptr 1)
    (inv : Mixing c p s t h j x ptr acc (n+1)) :
    ∃ u, Segment c.base c.caller t (byteTrace c.base ptr) u ∧
      Mixing c p s u h j x (ptr+1) (Hash.mix acc v) n ∧ u.mem = t.mem := by
  obtain ⟨fr,num,addr,count,accum,prime⟩ := inv

  have test20 : ¬ word (n+1) = 0 := fun eq =>
    Nat.succ_ne_zero n ((word_eq (i:=n+1) (j:=0) (by omega) (by decide)).mp eq)
  have down : word (n+1) + sign_extend (m:=64) (-1 : BitVec 12) = word n := by
    change word (n+1) + -1#64 = _
    rw [← BitVec.sub_eq_add_neg,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  let t0 := t
  have l0 := fr.live
  have ex20 := branch20 e l0 count
  dsimp only at ex20
  erw [if_neg test20] at ex20
  let t1 := proceed c.base 20 t0
  obtain ⟨h20,l1⟩ := l0.fall (j:=21) e rfl ex20
  have edge20 : Recorded c (event c.base 20) t0 t1 := h20.recorded rfl
  have r6at1 : t1.regs.get? .x6 = some (ptr) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact addr
  have pair21 := Live.readByte e l1 ok21 r6at1
  dsimp only at pair21
  have val21 : (p.view t1).byteAt ptr = v.toBitVec := data21
  rw [val21] at pair21
  let t2 := advanceRegister c.base 21 t1 .x30 (v.toBitVec.setWidth 64)
  obtain ⟨h21,l2⟩ := pair21
  have edge21 : Recorded c (event c.base 21 (some (ptr,1))) t1 t2 := by
    apply h21.recorded
    change event c.base 21 ((t1.regs.get? .x6).map (fun x => (x + (0#64),1))) = _
    rw [r6at1]; simp only [Option.map_some,BitVec.add_zero]
  let m22 := prepared c.base 22 t2
  have r28at2 : t2.regs.get? .x28 = some (acc) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact accum
  have r30at2 : t2.regs.get? .x30 = some (v.toBitVec.setWidth 64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex22 := HeapFree.RISCV64.execute_xor m22 _ (.Regidx 30) (.Regidx 28) (.Regidx 28) _ _ (reg28 m22 _ ((prepare_read (by decide)).trans r28at2)) (reg30 m22 _ ((prepare_read (by decide)).trans r30at2)) (put28 m22 _)
  let t3 := advanceRegister c.base 22 t2 .x28 (acc ^^^ v.toBitVec.setWidth 64)
  obtain ⟨h22,l3⟩ := l2.writeReg (j:=23) e .x28 (acc ^^^ v.toBitVec.setWidth 64) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t2 t3 := h22.recorded rfl
  let m23 := prepared c.base 23 t3
  have r28at3 : t3.regs.get? .x28 = some (acc ^^^ v.toBitVec.setWidth 64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r29at3 : t3.regs.get? .x29 = some (Hash.prime) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact prime
  have ex23 := ShellSize.RISCV64.execute_multiply m23 (.Regidx 28) (.Regidx 29) (.Regidx 28) _ _ _ (reg28 m23 _ ((prepare_read (by decide)).trans r28at3)) (reg29 m23 _ ((prepare_read (by decide)).trans r29at3)) (put28 m23 _)
  let t4 := advanceRegister c.base 23 t3 .x28 (Hash.mix acc v)
  obtain ⟨h23,l4⟩ := l3.writeReg (j:=24) e .x28 (Hash.mix acc v) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t3 t4 := h23.recorded rfl
  let m24 := prepared c.base 24 t4
  have r6at4 : t4.regs.get? .x6 = some (ptr) := by
    simp (disch := decide) only [t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r6at1
  have ex24 := Observed.RISCV64.execute_addi m24 _ (.Regidx 6) (.Regidx 6) (1) _ (reg6 m24 _ ((prepare_read (by decide)).trans r6at4)) (put6 m24 _)
  let t5 := advanceRegister c.base 24 t4 .x6 (ptr+1)
  obtain ⟨h24,l5⟩ := l4.writeReg (j:=25) e .x6 (ptr+1) rfl (by decide) rfl ex24
  have edge24 : Recorded c (event c.base 24) t4 t5 := h24.recorded rfl
  let m25 := prepared c.base 25 t5
  have r7at5 : t5.regs.get? .x7 = some (word (n+1)) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact count
  have ex25 := Observed.RISCV64.execute_addi m25 _ (.Regidx 7) (.Regidx 7) (-1) _ (reg7 m25 _ ((prepare_read (by decide)).trans r7at5)) (put7 m25 _)
  erw [down] at ex25
  let t6 := advanceRegister c.base 25 t5 .x7 (word n)
  obtain ⟨h25,l6⟩ := l5.writeReg (j:=26) e .x7 (word n) rfl (by decide) rfl ex25
  have edge25 : Recorded c (event c.base 25) t5 t6 := h25.recorded rfl
  let t7 := redirect c.base 26 20 t6
  obtain ⟨h26,l7⟩ := l6.taken (j:=20) e (jump26 e l6)
  have edge26 : Recorded c (event c.base 26) t6 t7 := h26.recorded rfl
  have r10at7 : t7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at7 : t7.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at7 : t7.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at7 : t7.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at7 : t7.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at7 : t7.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at7 : t7.regs.get? .x17 = j := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at7 : t7.regs.get? .x5 = some (word x.index) := by
    simp (disch := decide) only [t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact num
  have r6at7 : t7.regs.get? .x6 = some (ptr+1) := by
    simp (disch := decide) only [t7,t6,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r7at7 : t7.regs.get? .x7 = some (word n) := by
    simp (disch := decide) only [t7,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r28at7 : t7.regs.get? .x28 = some (Hash.mix acc v) := by
    simp (disch := decide) only [t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r29at7 : t7.regs.get? .x29 = some (Hash.prime) := by
    simp (disch := decide) only [t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact r29at3
  exact ⟨t7,edge20 (edge21 (edge22 (edge23 (edge24 (edge25 (edge26 (.done _))))))),⟨⟨l7,r10at7,r12at7,r13at7,r14at7,r15at7,r16at7,r17at7⟩,r5at7,r6at7,r7at7,r28at7,r29at7⟩,rfl⟩

theorem startReduce (e : Boundary c p s) {x : Entry} {h ptr acc : Word} {j : Option Word}
    (inv : Mixing c p s t h j x ptr acc 0) :
    ∃ u, Segment c.base c.caller t (reduceTrace c.base) u ∧
      Reducing c p s u h j x acc 0 64 ∧ u.mem = t.mem := by
  obtain ⟨fr,num,addr,count,accum,prime⟩ := inv
  have test20 : word 0 = 0 := rfl
  let t0 := t
  have l0 := fr.live
  have ex20 := branch20 e l0 count
  dsimp only at ex20
  erw [if_pos test20] at ex20
  let t1 := redirect c.base 20 27 t0
  obtain ⟨h20,l1⟩ := l0.taken (j:=27) e ex20
  have edge20 : Recorded c (event c.base 20) t0 t1 := h20.recorded rfl
  let m27 := prepared c.base 27 t1
  have ex27 := Observed.RISCV64.execute_addi m27 _ (.Regidx 0) (.Regidx 6) (0) 0 rfl (put6 m27 _)
  let t2 := advanceRegister c.base 27 t1 .x6 (word 0)
  obtain ⟨h27,l2⟩ := l1.writeReg (j:=28) e .x6 (word 0) rfl (by decide) rfl ex27
  have edge27 : Recorded c (event c.base 27) t1 t2 := h27.recorded rfl
  let m28 := prepared c.base 28 t2
  have ex28 := Observed.RISCV64.execute_addi m28 _ (.Regidx 0) (.Regidx 7) (64) 0 rfl (put7 m28 _)
  let t3 := advanceRegister c.base 28 t2 .x7 (word 64)
  obtain ⟨h28,l3⟩ := l2.writeReg (j:=29) e .x7 (word 64) rfl (by decide) rfl ex28
  have edge28 : Recorded c (event c.base 28) t2 t3 := h28.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at3 : t3.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have r13at3 : t3.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at3 : t3.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at3 : t3.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at3 : t3.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at3 : t3.regs.get? .x17 = j := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at3 : t3.regs.get? .x5 = some (word x.index) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact num
  have r6at3 : t3.regs.get? .x6 = some (word 0) := by
    simp (disch := decide) only [t3,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r7at3 : t3.regs.get? .x7 = some (word 64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r28at3 : t3.regs.get? .x28 = some (acc) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact accum
  exact ⟨t3,edge20 (edge27 (edge28 (.done _))),⟨⟨l3,r10at3,r12at3,r13at3,r14at3,r15at3,r16at3,r17at3⟩,r5at3,r6at3,r7at3,r28at3⟩,rfl⟩

end Libp2p.IdxDel.RISCV64
