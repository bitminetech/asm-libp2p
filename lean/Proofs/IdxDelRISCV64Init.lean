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




theorem initHash (e : Boundary c p s) {x : Entry} (hx : x ∈ c.q.target :: c.q.entries)
    {h : Word} {j : Option Word} (inv : HashStart c p s t h j x)
    (data7 : loadWord p t (row c.table c.q x) = word x.length) :
    ∃ u, Segment c.base c.caller t (initTrace c.base (row c.table c.q x)) u ∧
      Mixing c p s u h j x (row c.table c.q x+8) Hash.offsetBasis x.length ∧ u.mem = t.mem := by
  obtain ⟨fr,num⟩ := inv
  have baseEq : word x.index * word c.q.stride + c.table = row c.table c.q x := by
    rw [row,word,BitVec.ofNat_mul,BitVec.add_comm]
  let t0 := t
  have l0 := fr.live
  let m5 := prepared c.base 5 t0
  have ex5 := ShellSize.RISCV64.execute_multiply m5 (.Regidx 5) (.Regidx 15) (.Regidx 6) _ _ _ (reg5 m5 _ ((prepare_read (by decide)).trans num)) (reg15 m5 _ ((prepare_read (by decide)).trans fr.stride)) (put6 m5 _)
  let t1 := advanceRegister c.base 5 t0 .x6 (word x.index * word c.q.stride)
  obtain ⟨h5,l1⟩ := l0.writeReg (j:=6) e .x6 (word x.index * word c.q.stride) rfl (by decide) rfl ex5
  have edge5 : Recorded c (event c.base 5) t0 t1 := h5.recorded rfl
  let m6 := prepared c.base 6 t1
  have r6at1 : t1.regs.get? .x6 = some (word x.index * word c.q.stride) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have r12at1 : t1.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact fr.table
  have ex6 := Observed.RISCV64.execute_add m6 _ (.Regidx 12) (.Regidx 6) (.Regidx 6) _ _ (reg6 m6 _ ((prepare_read (by decide)).trans r6at1)) (reg12 m6 _ ((prepare_read (by decide)).trans r12at1)) (put6 m6 _)
  erw [baseEq] at ex6
  let t2 := advanceRegister c.base 6 t1 .x6 (row c.table c.q x)
  obtain ⟨h6,l2⟩ := l1.writeReg (j:=7) e .x6 (row c.table c.q x) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t1 t2 := h6.recorded rfl
  have r6at2 : t2.regs.get? .x6 = some (row c.table c.q x) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ok7 : c.readable (row c.table c.q x) 8 := readRow e hx
  let t3 := advanceRegister c.base 7 t2 .x7 (word x.length)
  obtain ⟨h7,l3⟩ := l2.load (j:=8) (ptr:=row c.table c.q x) (a:=row c.table c.q x) (word:=word x.length) e
    (.Regidx 6) (.Regidx 7) 0 .x7 id rfl ok7 ok7.1 (BitVec.add_zero _)
    (reg6 _ _ ((prepare_read (by decide)).trans r6at2)) data7 put7 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (row c.table c.q x,8))) t2 t3 := by
    apply h7.recorded
    change event c.base 7 ((t2.regs.get? .x6).map (fun x => (x + (0#64),8))) = _
    rw [r6at2]; simp only [Option.map_some,BitVec.add_zero]
  let m8 := prepared c.base 8 t3
  have r6at3 : t3.regs.get? .x6 = some (row c.table c.q x) := by
    simp (disch := decide) only [t3,advance_other,proceeded,redirected,store_other]
    exact r6at2
  have ex8 := Observed.RISCV64.execute_addi m8 _ (.Regidx 6) (.Regidx 6) (8) _ (reg6 m8 _ ((prepare_read (by decide)).trans r6at3)) (put6 m8 _)
  let t4 := advanceRegister c.base 8 t3 .x6 (row c.table c.q x + 8)
  obtain ⟨h8,l4⟩ := l3.writeReg (j:=9) e .x6 (row c.table c.q x + 8) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t3 t4 := h8.recorded rfl
  let m9 := prepared c.base 9 t4
  have ex9 := ShellLayout.RISCV64.execute_lui m9 (.Regidx 28) 0xffcbf _ (put28 m9 _)
  let t5 := advanceRegister c.base 9 t4 .x28 (0xffffffffffcbf000#64)
  obtain ⟨h9,l5⟩ := l4.writeReg (j:=10) e .x28 (0xffffffffffcbf000#64) rfl (by decide) rfl ex9
  have edge9 : Recorded c (event c.base 9) t4 t5 := h9.recorded rfl
  let m10 := prepared c.base 10 t5
  have r28at5 : t5.regs.get? .x28 = some (0xffffffffffcbf000#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex10 := Observed.RISCV64.execute_addi m10 _ (.Regidx 28) (.Regidx 28) (669) _ (reg28 m10 _ ((prepare_read (by decide)).trans r28at5)) (put28 m10 _)
  let t6 := advanceRegister c.base 10 t5 .x28 (0xffffffffffcbf29d#64)
  obtain ⟨h10,l6⟩ := l5.writeReg (j:=11) e .x28 (0xffffffffffcbf29d#64) rfl (by decide) rfl ex10
  have edge10 : Recorded c (event c.base 10) t5 t6 := h10.recorded rfl
  let m11 := prepared c.base 11 t6
  have r28at6 : t6.regs.get? .x28 = some (0xffffffffffcbf29d#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex11 := execute_slli14 m11 _ (.Regidx 28) (.Regidx 28) _ (reg28 m11 _ ((prepare_read (by decide)).trans r28at6)) (put28 m11 _)
  let t7 := advanceRegister c.base 11 t6 .x28 (0xfffffff2fca74000#64)
  obtain ⟨h11,l7⟩ := l6.writeReg (j:=12) e .x28 (0xfffffff2fca74000#64) rfl (by decide) rfl ex11
  have edge11 : Recorded c (event c.base 11) t6 t7 := h11.recorded rfl
  let m12 := prepared c.base 12 t7
  have r28at7 : t7.regs.get? .x28 = some (0xfffffff2fca74000#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex12 := Observed.RISCV64.execute_addi m12 _ (.Regidx 28) (.Regidx 28) (-1759) _ (reg28 m12 _ ((prepare_read (by decide)).trans r28at7)) (put28 m12 _)
  let t8 := advanceRegister c.base 12 t7 .x28 (0xfffffff2fca73921#64)
  obtain ⟨h12,l8⟩ := l7.writeReg (j:=13) e .x28 (0xfffffff2fca73921#64) rfl (by decide) rfl ex12
  have edge12 : Recorded c (event c.base 12) t7 t8 := h12.recorded rfl
  let m13 := prepared c.base 13 t8
  have r28at8 : t8.regs.get? .x28 = some (0xfffffff2fca73921#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex13 := execute_slli13 m13 _ (.Regidx 28) (.Regidx 28) _ (reg28 m13 _ ((prepare_read (by decide)).trans r28at8)) (put28 m13 _)
  let t9 := advanceRegister c.base 13 t8 .x28 (0xfffe5f94e7242000#64)
  obtain ⟨h13,l9⟩ := l8.writeReg (j:=14) e .x28 (0xfffe5f94e7242000#64) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t8 t9 := h13.recorded rfl
  let m14 := prepared c.base 14 t9
  have r28at9 : t9.regs.get? .x28 = some (0xfffe5f94e7242000#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex14 := Observed.RISCV64.execute_addi m14 _ (.Regidx 28) (.Regidx 28) (273) _ (reg28 m14 _ ((prepare_read (by decide)).trans r28at9)) (put28 m14 _)
  let t10 := advanceRegister c.base 14 t9 .x28 (0xfffe5f94e7242111#64)
  obtain ⟨h14,l10⟩ := l9.writeReg (j:=15) e .x28 (0xfffe5f94e7242111#64) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t9 t10 := h14.recorded rfl
  let m15 := prepared c.base 15 t10
  have r28at10 : t10.regs.get? .x28 = some (0xfffe5f94e7242111#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex15 := execute_slli13 m15 _ (.Regidx 28) (.Regidx 28) _ (reg28 m15 _ ((prepare_read (by decide)).trans r28at10)) (put28 m15 _)
  let t11 := advanceRegister c.base 15 t10 .x28 (0xcbf29ce484222000#64)
  obtain ⟨h15,l11⟩ := l10.writeReg (j:=16) e .x28 (0xcbf29ce484222000#64) rfl (by decide) rfl ex15
  have edge15 : Recorded c (event c.base 15) t10 t11 := h15.recorded rfl
  let m16 := prepared c.base 16 t11
  have r28at11 : t11.regs.get? .x28 = some (0xcbf29ce484222000#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex16 := Observed.RISCV64.execute_addi m16 _ (.Regidx 28) (.Regidx 28) (805) _ (reg28 m16 _ ((prepare_read (by decide)).trans r28at11)) (put28 m16 _)
  let t12 := advanceRegister c.base 16 t11 .x28 (Hash.offsetBasis)
  obtain ⟨h16,l12⟩ := l11.writeReg (j:=17) e .x28 (Hash.offsetBasis) rfl (by decide) rfl ex16
  have edge16 : Recorded c (event c.base 16) t11 t12 := h16.recorded rfl
  let m17 := prepared c.base 17 t12
  have ex17 := Observed.RISCV64.execute_addi m17 _ (.Regidx 0) (.Regidx 29) (1) 0 rfl (put29 m17 _)
  let t13 := advanceRegister c.base 17 t12 .x29 (1#64)
  obtain ⟨h17,l13⟩ := l12.writeReg (j:=18) e .x29 (1#64) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t12 t13 := h17.recorded rfl
  let m18 := prepared c.base 18 t13
  have r29at13 : t13.regs.get? .x29 = some (1#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex18 := execute_slli40 m18 _ (.Regidx 29) (.Regidx 29) _ (reg29 m18 _ ((prepare_read (by decide)).trans r29at13)) (put29 m18 _)
  let t14 := advanceRegister c.base 18 t13 .x29 (0x10000000000#64)
  obtain ⟨h18,l14⟩ := l13.writeReg (j:=19) e .x29 (0x10000000000#64) rfl (by decide) rfl ex18
  have edge18 : Recorded c (event c.base 18) t13 t14 := h18.recorded rfl
  let m19 := prepared c.base 19 t14
  have r29at14 : t14.regs.get? .x29 = some (0x10000000000#64) := by
    exact (advance_known _ _ _ _ _ (by decide))
  have ex19 := Observed.RISCV64.execute_addi m19 _ (.Regidx 29) (.Regidx 29) (435) _ (reg29 m19 _ ((prepare_read (by decide)).trans r29at14)) (put29 m19 _)
  let t15 := advanceRegister c.base 19 t14 .x29 (Hash.prime)
  obtain ⟨h19,l15⟩ := l14.writeReg (j:=20) e .x29 (Hash.prime) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t14 t15 := h19.recorded rfl
  have r10at15 : t15.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.idx
  have r12at15 : t15.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact r12at1
  have r13at15 : t15.regs.get? .x13 = some (word c.q.slots) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.slots
  have r14at15 : t15.regs.get? .x14 = some (word c.q.target.index) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.target
  have r15at15 : t15.regs.get? .x15 = some (word c.q.stride) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.stride
  have r16at15 : t15.regs.get? .x16 = some (h) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.hole
  have r17at15 : t15.regs.get? .x17 = j := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact fr.cur
  have r5at15 : t15.regs.get? .x5 = some (word x.index) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact num
  have r6at15 : t15.regs.get? .x6 = some (row c.table c.q x + 8) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r7at15 : t15.regs.get? .x7 = some (word x.length) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r28at15 : t15.regs.get? .x28 = some (Hash.offsetBasis) := by
    simp (disch := decide) only [t15,t14,t13,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r29at15 : t15.regs.get? .x29 = some (Hash.prime) := by
    exact (advance_known _ _ _ _ _ (by decide))
  exact ⟨t15,edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (.done _))))))))))))))),⟨⟨l15,r10at15,r12at15,r13at15,r14at15,r15at15,r16at15,r17at15⟩,r5at15,r6at15,r7at15,r28at15,r29at15⟩,rfl⟩

end Libp2p.IdxDel.RISCV64
