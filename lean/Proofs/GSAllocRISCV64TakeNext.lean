import Proofs.GSAllocRISCV64Frame
noncomputable section
namespace Libp2p.GSAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


variable {k j pos : Nat}

theorem runTakeNext (e : Boundary c p s) (lo : 6 ≤ j) (le : j ≤ k) (hi : k ≤ c.q.top) (found : c.q.first k = some pos)
    {y : Nat} (next : c.q.next pos = some y)
    (h : Seeking c p s t j k) :
    ∃ u, Segment c.base c.caller t (record c (.take k pos)) u ∧ Selected c p s u j k pos ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.take k pos))).mem := by
  let t0 := t
  have l0 := h.live
  have low := Nat.le_trans lo le
  have top : k ≤ c.q.top := hi
  have hs := headSlot e.valid top
  have entry := e.fields.first _ low top
  rw [found] at entry
  change _ = word pos at entry
  have free := e.valid.free _ low top _ found
  have nz := notNil e.valid (header free.1)
  have sn := (blockSlots e.valid free.1).2.1
  have w1 := afterOut e (word (c.q.start+pos+16))
  have rd := (outputRead e sn (word (c.q.start+pos+16))).trans (e.fields.next _ low top _ found)
  rw [next] at rd
  change _ = word y at rd
  have w2 := Before.store e w1 hs (Nat.ne_of_lt (headBelow e.valid top)) (word y)
  have follow := (free.2.2 _ next).1
  have nz2 := notNil e.valid (header follow)
  obtain ⟨_,_,sp,off⟩ := blockSlots e.valid follow
  have w3 := Before.store e w2 sp (by omega) nilLink
  have eq14 : (c.state+word (head k)) + 0#64 = c.state+word (head k) := by rw [BitVec.add_zero]
  have read14 : loadWord p t0 (c.state+word (head k)) = word pos := by
    rw [sameRead p (show t0.mem = s.mem from h.mem)]
    exact entry
  let t1 := advanceRegister c.base 15 t0 .x17 (word pos)
  obtain ⟨h14,l1⟩ := l0.load (j:=16) (ptr:=(c.state+word (head k))) (a:=c.state+word (head k)) (word:=word pos) e
    (.Regidx 15) (.Regidx 17) 0 .x17 id rfl (readSlot (hs)) (aligned_offset _ (head k) e.stateAligned (hs).1) eq14
    (reg15 _ _ ((prepare_read (by decide)).trans h.hd)) read14 put17 rfl (by decide) rfl
  have edge14 : Recorded c (event c.base 15 (some (c.state+word (head k),8))) t0 t1 := by
    apply h14.recorded
    change event c.base 15 ((t0.regs.get? .x15).map (fun x => (x + 0#64,8))) = _
    rw [h.hd,Option.map_some,eq14]
  have at1_17 : t1.regs.get? .x17 = some (word pos) := advance_known _ _ _ _ _ (by decide)
  have at1_7 : t1.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.nil
  have ex15 := branch16 e l1 at1_17 at1_7
  have test15 : ((word pos) ≠ (nilLink)) := nz
  dsimp only at ex15
  erw [if_pos test15] at ex15
  let t2 := redirect c.base 16 22 t1
  obtain ⟨h15,l2⟩ := l1.taken (j:=22) e ex15
  have edge15 : Recorded c (event c.base 16) t1 t2 := h15.recorded rfl
  have at2_10 : t2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.state
  have eq21 : (c.state) + 1464#64 = c.state+word (1464) := by rfl
  have read21 : loadWord p t2 (c.state+word (1464)) = word c.q.start := by
    rw [sameRead p (show t2.mem = s.mem from h.mem)]
    exact e.fields.start
  let t3 := advanceRegister c.base 22 t2 .x5 (word c.q.start)
  obtain ⟨h21,l3⟩ := l2.load (j:=23) (ptr:=(c.state)) (a:=c.state+word (1464)) (word:=word c.q.start) e
    (.Regidx 10) (.Regidx 5) 1464 .x5 id rfl (readSlot (offSlot e.valid)) (aligned_offset _ (1464) e.stateAligned (offSlot e.valid).1) eq21
    (reg10 _ _ ((prepare_read (by decide)).trans at2_10)) read21 put5 rfl (by decide) rfl
  have edge21 : Recorded c (event c.base 22 (some (c.state+word (1464),8))) t2 t3 := by
    apply h21.recorded
    change event c.base 22 ((t2.regs.get? .x10).map (fun x => (x + 1464#64,8))) = _
    rw [at2_10,Option.map_some,eq21]
  have at3_5 : t3.regs.get? .x5 = some (word c.q.start) := advance_known _ _ _ _ _ (by decide)
  have at3_17 : t3.regs.get? .x17 = some (word pos) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact at1_17
  have ex22 := Observed.RISCV64.execute_add (prepared c.base 23 t3) _ (.Regidx 17) (.Regidx 5) (.Regidx 5)
    (word c.q.start) (word pos) (reg5 _ _ ((prepare_read (by decide)).trans at3_5)) (reg17 _ _ ((prepare_read (by decide)).trans at3_17)) (put5 _ _)
  have value22 : (word c.q.start) + (word pos) = word (c.q.start+pos) := (BitVec.ofNat_add ..).symm
  erw [value22] at ex22
  let t4 := advanceRegister c.base 23 t3 .x5 (word (c.q.start+pos))
  obtain ⟨h22,l4⟩ := l3.writeReg (j:=24) e .x5 (word (c.q.start+pos)) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 23) t3 t4 := h22.recorded rfl
  have at4_5 : t4.regs.get? .x5 = some (word (c.q.start+pos)) := advance_known _ _ _ _ _ (by decide)
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 24 t4) _ (.Regidx 5) (.Regidx 6) (16) (word (c.q.start+pos)) (reg5 _ _ ((prepare_read (by decide)).trans at4_5)) (put6 _ _)
  have value23 : (word (c.q.start+pos)) + sign_extend (m:=64) (16#12) = word (c.q.start+pos+16) := (BitVec.ofNat_add ..).symm
  erw [value23] at ex23
  let t5 := advanceRegister c.base 24 t4 .x6 (word (c.q.start+pos+16))
  obtain ⟨h23,l5⟩ := l4.writeReg (j:=25) e .x6 (word (c.q.start+pos+16)) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 24) t4 t5 := h23.recorded rfl
  have at5_6 : t5.regs.get? .x6 = some (word (c.q.start+pos+16)) := advance_known _ _ _ _ _ (by decide)
  have at5_12 : t5.regs.get? .x12 = some (c.output) := by
    simp (disch := decide) only [t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.dst
  have eq24 : (c.output) + 0#64 = c.output := by rw [BitVec.add_zero]
  let t6 := storeAdvanced p c.base 25 t5 (c.output) (word (c.q.start+pos+16))
  obtain ⟨h24,l6⟩ := l5.store (j:=26) (ptr:=(c.output)) (a:=c.output) (word:=(word (c.q.start+pos+16)))
    e (.Regidx 6) (.Regidx 12) 0 rfl (.inl rfl) e.outputAligned eq24
    (reg12 _ _ ((prepare_read (by decide)).trans at5_12)) (reg6 _ _ ((prepare_read (by decide)).trans at5_6)) rfl
  have edge24 : Recorded c (event c.base 25 (some (c.output,8))) t5 t6 := by
    apply h24.recorded
    change event c.base 25 ((t5.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [at5_12,Option.map_some,eq24]
  have at6_10 : t6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact at2_10
  have at6_5 : t6.regs.get? .x5 = some (word (c.q.start+pos)) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact at4_5
  have ex25 := Observed.RISCV64.execute_add (prepared c.base 26 t6) _ (.Regidx 5) (.Regidx 10) (.Regidx 5)
    (c.state) (word (c.q.start+pos)) (reg10 _ _ ((prepare_read (by decide)).trans at6_10)) (reg5 _ _ ((prepare_read (by decide)).trans at6_5)) (put5 _ _)
  let t7 := advanceRegister c.base 26 t6 .x5 (c.state+word (c.q.start+pos))
  obtain ⟨h25,l7⟩ := l6.writeReg (j:=27) e .x5 (c.state+word (c.q.start+pos)) rfl (by decide) rfl ex25
  have edge25 : Recorded c (event c.base 26) t6 t7 := h25.recorded rfl
  have at7_5 : t7.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := advance_known _ _ _ _ _ (by decide)
  have eq26 : (c.state+word (c.q.start+pos)) + 8#64 = c.state+word (c.q.start+pos+8) := by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  have read26 : loadWord p t7 (c.state+word (c.q.start+pos+8)) = word y := by
    rw [sameRead p (show t7.mem = (storeWord p s c.output (word (c.q.start+pos+16))).mem from storeEq h.mem _ _ p)]
    exact rd
  let t8 := advanceRegister c.base 27 t7 .x6 (word y)
  obtain ⟨h26,l8⟩ := l7.load (j:=28) (ptr:=(c.state+word (c.q.start+pos))) (a:=c.state+word (c.q.start+pos+8)) (word:=word y) e
    (.Regidx 5) (.Regidx 6) 8 .x6 id rfl (readSlot (sn)) (aligned_offset _ (c.q.start+pos+8) e.stateAligned (sn).1) eq26
    (reg5 _ _ ((prepare_read (by decide)).trans at7_5)) read26 put6 rfl (by decide) rfl
  have edge26 : Recorded c (event c.base 27 (some (c.state+word (c.q.start+pos+8),8))) t7 t8 := by
    apply h26.recorded
    change event c.base 27 ((t7.regs.get? .x5).map (fun x => (x + 8#64,8))) = _
    rw [at7_5,Option.map_some,eq26]
  have at8_6 : t8.regs.get? .x6 = some (word y) := advance_known _ _ _ _ _ (by decide)
  have at8_15 : t8.regs.get? .x15 = some (c.state+word (head k)) := by
    simp (disch := decide) only [t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.hd
  have eq27 : (c.state+word (head k)) + 0#64 = c.state+word (head k) := by rw [BitVec.add_zero]
  let t9 := storeAdvanced p c.base 28 t8 (c.state+word (head k)) (word y)
  obtain ⟨h27,l9⟩ := l8.store (j:=29) (ptr:=(c.state+word (head k))) (a:=c.state+word (head k)) (word:=(word y))
    e (.Regidx 6) (.Regidx 15) 0 rfl (writeSlot (hs)) (aligned_offset _ (head k) e.stateAligned (hs).1) eq27
    (reg15 _ _ ((prepare_read (by decide)).trans at8_15)) (reg6 _ _ ((prepare_read (by decide)).trans at8_6)) rfl
  have edge27 : Recorded c (event c.base 28 (some (c.state+word (head k),8))) t8 t9 := by
    apply h27.recorded
    change event c.base 28 ((t8.regs.get? .x15).map (fun x => (x + 0#64,8))) = _
    rw [at8_15,Option.map_some,eq27]
  have at9_6 : t9.regs.get? .x6 = some (word y) := by
    simp (disch := decide) only [t9,advance_other,proceeded,redirected,store_other]
    exact at8_6
  have at9_7 : t9.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,t2,advance_other,proceeded,redirected,store_other]
    exact at1_7
  have ex28 := branch29 e l9 at9_6 at9_7
  have test28 : ¬((word y) = (nilLink)) := nz2
  dsimp only at ex28
  erw [if_neg test28] at ex28
  let t10 := proceed c.base 29 t9
  obtain ⟨h28,l10⟩ := l9.fall (j:=30) e rfl ex28
  have edge28 : Recorded c (event c.base 29) t9 t10 := h28.recorded rfl
  have at10_6 : t10.regs.get? .x6 = some (word y) := by
    simp (disch := decide) only [t10,advance_other,proceeded,redirected,store_other]
    exact at9_6
  have at10_17 : t10.regs.get? .x17 = some (word pos) := by
    simp (disch := decide) only [t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact at3_17
  have ex29 := Observed.RISCV64.execute_sub (prepared c.base 30 t10) _ (.Regidx 17) (.Regidx 6) (.Regidx 6)
    (word y) (word pos) (reg6 _ _ ((prepare_read (by decide)).trans at10_6)) (reg17 _ _ ((prepare_read (by decide)).trans at10_17)) (put6 _ _)
  let t11 := advanceRegister c.base 30 t10 .x6 (word y - word pos)
  obtain ⟨h29,l11⟩ := l10.writeReg (j:=31) e .x6 (word y - word pos) rfl (by decide) rfl ex29
  have edge29 : Recorded c (event c.base 30) t10 t11 := h29.recorded rfl
  have at11_6 : t11.regs.get? .x6 = some (word y - word pos) := advance_known _ _ _ _ _ (by decide)
  have at11_5 : t11.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t11,t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact at7_5
  have ex30 := Observed.RISCV64.execute_add (prepared c.base 31 t11) _ (.Regidx 6) (.Regidx 5) (.Regidx 6)
    (c.state+word (c.q.start+pos)) (word y - word pos) (reg5 _ _ ((prepare_read (by decide)).trans at11_5)) (reg6 _ _ ((prepare_read (by decide)).trans at11_6)) (put6 _ _)
  have value30 : (c.state+word (c.q.start+pos)) + (word y - word pos) = c.state+word (c.q.start+y) := by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]; rw [BitVec.add_comm _ (_ - _),BitVec.sub_add_cancel]
  erw [value30] at ex30
  let t12 := advanceRegister c.base 31 t11 .x6 (c.state+word (c.q.start+y))
  obtain ⟨h30,l12⟩ := l11.writeReg (j:=32) e .x6 (c.state+word (c.q.start+y)) rfl (by decide) rfl ex30
  have edge30 : Recorded c (event c.base 31) t11 t12 := h30.recorded rfl
  have at12_6 : t12.regs.get? .x6 = some (c.state+word (c.q.start+y)) := advance_known _ _ _ _ _ (by decide)
  have eq31 : (c.state+word (c.q.start+y)) + 16#64 = c.state+word (c.q.start+y+16) := by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  have at12_7 : t12.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t12,t11,t10,advance_other,proceeded,redirected,store_other]
    exact at9_7
  let t13 := storeAdvanced p c.base 32 t12 (c.state+word (c.q.start+y+16)) (nilLink)
  obtain ⟨h31,l13⟩ := l12.store (j:=33) (ptr:=(c.state+word (c.q.start+y))) (a:=c.state+word (c.q.start+y+16)) (word:=(nilLink))
    e (.Regidx 7) (.Regidx 6) 16 rfl (writeSlot (sp)) (aligned_offset _ (c.q.start+y+16) e.stateAligned (sp).1) eq31
    (reg6 _ _ ((prepare_read (by decide)).trans at12_6)) (reg7 _ _ ((prepare_read (by decide)).trans at12_7)) rfl
  have edge31 : Recorded c (event c.base 32 (some (c.state+word (c.q.start+y+16),8))) t12 t13 := by
    apply h31.recorded
    change event c.base 32 ((t12.regs.get? .x6).map (fun x => (x + 16#64,8))) = _
    rw [at12_6,Option.map_some,eq31]
  rw [record,edits,next]
  simp only [applyEdits,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,List.append_nil,Option.elim,link,HeapFree.link,usage,HeapFree.usage,payload]
  have at13_10 : t13.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,advance_other,proceeded,redirected,store_other]
    exact at6_10
  have at13_11 : t13.regs.get? .x11 = some (word (2^j)) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.req
  have at13_13 : t13.regs.get? .x13 = some (word k) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.ord
  have at13_14 : t13.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.width
  have at13_15 : t13.regs.get? .x15 = some (c.state+word (head k)) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,advance_other,proceeded,redirected,store_other]
    exact at8_15
  have at13_16 : t13.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.cap
  have at13_17 : t13.regs.get? .x17 = some (word pos) := by
    simp (disch := decide) only [t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact at10_17
  have at13_5 : t13.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t13,t12,advance_other,proceeded,redirected,store_other]
    exact at11_5
  have at13_7 : t13.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t13,advance_other,proceeded,redirected,store_other]
    exact at12_7
  have finalDst : t13.regs.get? .x12 = some c.output := by
    simp (disch := decide) only [t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.dst
  exact ⟨t13,edge14 (edge15 (edge21 (edge22 (edge23 (edge24 (edge25 (edge26 (edge27 (edge28 (edge29 (edge30 (edge31 (.done _))))))))))))),⟨⟨l13,at13_10,at13_11,at13_13,at13_14,at13_15,at13_16⟩,at13_17,at13_5,at13_7,finalDst,w3.same (u:=t13) (storeEq (storeEq (storeEq h.mem _ _ p) _ _ p) _ _ p)⟩,rfl⟩

end Libp2p.GSAlloc.RISCV64
