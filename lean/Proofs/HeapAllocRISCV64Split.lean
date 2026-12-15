import Proofs.HeapAllocRISCV64Frame
noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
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

theorem runSplit (e : Boundary c p s) (lo : 6 ≤ j) (le : j ≤ k) (block : Block c.q (k+1) pos)
    (h : Splitting c p s t j (k+1) pos) :
    ∃ u, Segment c.base c.caller t (record c (.split k pos)) u ∧ Splitting c p s u j k pos ∧
      u.mem = (applyEdits (storeWord p) c.state c.output t (edits c.q (.split k pos))).mem := by
  let t0 := t
  have l0 := h.live
  have top := block.2.1
  have hi := Nat.le_trans top (Nat.le_trans e.valid.upper (show 40 ≤ 41 by decide))
  have hs := headSlot e.valid (Nat.le_trans (Nat.le_succ _) top)
  have ub := upperBlock block (Nat.le_trans lo le)
  obtain ⟨sa,sb,sc,off⟩ := blockSlots e.valid ub
  rw [←Nat.add_assoc] at sa sb sc off
  have w1 := Before.store e h.before hs (Nat.ne_of_lt (headBelow e.valid (by omega : k ≤ c.q.top))) (word (pos+2^k))
  have w2 := Before.store e w1 sa (by omega) (freeTag k)
  have w3 := Before.store e w2 sb (by omega) nilLink
  have w4 := Before.store e w3 sc (by omega) nilLink
  have ex32 := branch32 e l0 h.width h.req
  have test32 : ¬((word (2^(k+1))) = (word (2^j))) := widthsNe (show j < k+1 by omega) hi
  dsimp only at ex32
  erw [if_neg test32] at ex32
  let t1 := proceed c.base 32 t0
  obtain ⟨h32,l1⟩ := l0.fall (j:=33) e rfl ex32
  have edge32 : Recorded c (event c.base 32) t0 t1 := h32.recorded rfl
  have at1_13 : t1.regs.get? .x13 = some (word (k+1)) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected,store_other]
    exact h.ord
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 t1) _ (.Regidx 13) (.Regidx 13) (-1) (word (k+1)) (reg13 _ _ ((prepare_read (by decide)).trans at1_13)) (put13 _ _)
  have value33 : (word (k+1)) + sign_extend (m:=64) (-1#12) = word k := by rw [show word (k+1) = word k + 1#64 from BitVec.ofNat_add ..,BitVec.add_assoc]; change word k + 0#64 = _; exact BitVec.add_zero _
  erw [value33] at ex33
  let t2 := advanceRegister c.base 33 t1 .x13 (word k)
  obtain ⟨h33,l2⟩ := l1.writeReg (j:=34) e .x13 (word k) rfl (by decide) rfl ex33
  have edge33 : Recorded c (event c.base 33) t1 t2 := h33.recorded rfl
  have at2_13 : t2.regs.get? .x13 = some (word k) := advance_known _ _ _ _ _ (by decide)
  have at2_14 : t2.regs.get? .x14 = some (word (2^(k+1))) := by
    simp (disch := decide) only [t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.width
  have ex34 := execute_srli (prepared c.base 34 t2) _ (.Regidx 14) (.Regidx 14) (word (2^(k+1))) (reg14 _ _ ((prepare_read (by decide)).trans at2_14)) (put14 _ _)
  have value34 : (word (2^(k+1))) >>> (1:Nat) = word (2^k) := shrink hi
  erw [value34] at ex34
  let t3 := advanceRegister c.base 34 t2 .x14 (word (2^k))
  obtain ⟨h34,l3⟩ := l2.writeReg (j:=35) e .x14 (word (2^k)) rfl (by decide) rfl ex34
  have edge34 : Recorded c (event c.base 34) t2 t3 := h34.recorded rfl
  have at3_14 : t3.regs.get? .x14 = some (word (2^k)) := advance_known _ _ _ _ _ (by decide)
  have at3_15 : t3.regs.get? .x15 = some (c.state+word (head (k+1))) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.hd
  have ex35 := Observed.RISCV64.execute_addi (prepared c.base 35 t3) _ (.Regidx 15) (.Regidx 15) (-8) (c.state+word (head (k+1))) (reg15 _ _ ((prepare_read (by decide)).trans at3_15)) (put15 _ _)
  have value35 : (c.state+word (head (k+1))) + sign_extend (m:=64) (-8#12) = c.state+word (head k) := by rw [←nextHead,BitVec.add_assoc,BitVec.add_assoc]; change c.state + (word (head k) + 0#64) = _; rw [BitVec.add_zero]
  erw [value35] at ex35
  let t4 := advanceRegister c.base 35 t3 .x15 (c.state+word (head k))
  obtain ⟨h35,l4⟩ := l3.writeReg (j:=36) e .x15 (c.state+word (head k)) rfl (by decide) rfl ex35
  have edge35 : Recorded c (event c.base 35) t3 t4 := h35.recorded rfl
  have at4_15 : t4.regs.get? .x15 = some (c.state+word (head k)) := advance_known _ _ _ _ _ (by decide)
  have at4_17 : t4.regs.get? .x17 = some (word pos) := by
    simp (disch := decide) only [t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.posReg
  have at4_14 : t4.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t4,advance_other,proceeded,redirected,store_other]
    exact at3_14
  have ex36 := Observed.RISCV64.execute_add (prepared c.base 36 t4) _ (.Regidx 14) (.Regidx 17) (.Regidx 6)
    (word pos) (word (2^k)) (reg17 _ _ ((prepare_read (by decide)).trans at4_17)) (reg14 _ _ ((prepare_read (by decide)).trans at4_14)) (put6 _ _)
  have value36 : (word pos) + (word (2^k)) = word (pos+2^k) := (BitVec.ofNat_add ..).symm
  erw [value36] at ex36
  let t5 := advanceRegister c.base 36 t4 .x6 (word (pos+2^k))
  obtain ⟨h36,l5⟩ := l4.writeReg (j:=37) e .x6 (word (pos+2^k)) rfl (by decide) rfl ex36
  have edge36 : Recorded c (event c.base 36) t4 t5 := h36.recorded rfl
  have at5_6 : t5.regs.get? .x6 = some (word (pos+2^k)) := advance_known _ _ _ _ _ (by decide)
  have at5_15 : t5.regs.get? .x15 = some (c.state+word (head k)) := by
    simp (disch := decide) only [t5,advance_other,proceeded,redirected,store_other]
    exact at4_15
  have eq37 : (c.state+word (head k)) + 0#64 = c.state+word (head k) := by rw [BitVec.add_zero]
  let t6 := storeAdvanced p c.base 37 t5 (c.state+word (head k)) (word (pos+2^k))
  obtain ⟨h37,l6⟩ := l5.store (j:=38) (ptr:=(c.state+word (head k))) (a:=c.state+word (head k)) (word:=(word (pos+2^k)))
    e (.Regidx 6) (.Regidx 15) 0 rfl (writeSlot (hs)) (aligned_offset _ (head k) e.stateAligned (hs).1) eq37
    (reg15 _ _ ((prepare_read (by decide)).trans at5_15)) (reg6 _ _ ((prepare_read (by decide)).trans at5_6)) rfl
  have edge37 : Recorded c (event c.base 37 (some (c.state+word (head k),8))) t5 t6 := by
    apply h37.recorded
    change event c.base 37 ((t5.regs.get? .x15).map (fun x => (x + 0#64,8))) = _
    rw [at5_15,Option.map_some,eq37]
  have at6_5 : t6.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.blk
  have at6_14 : t6.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact at4_14
  have ex38 := Observed.RISCV64.execute_add (prepared c.base 38 t6) _ (.Regidx 14) (.Regidx 5) (.Regidx 6)
    (c.state+word (c.q.start+pos)) (word (2^k)) (reg5 _ _ ((prepare_read (by decide)).trans at6_5)) (reg14 _ _ ((prepare_read (by decide)).trans at6_14)) (put6 _ _)
  have value38 : (c.state+word (c.q.start+pos)) + (word (2^k)) = c.state+word (c.q.start+pos+2^k) := by rw [BitVec.add_assoc]; exact congrArg _ (BitVec.ofNat_add ..).symm
  erw [value38] at ex38
  let t7 := advanceRegister c.base 38 t6 .x6 (c.state+word (c.q.start+pos+2^k))
  obtain ⟨h38,l7⟩ := l6.writeReg (j:=39) e .x6 (c.state+word (c.q.start+pos+2^k)) rfl (by decide) rfl ex38
  have edge38 : Recorded c (event c.base 38) t6 t7 := h38.recorded rfl
  have at7_6 : t7.regs.get? .x6 = some (c.state+word (c.q.start+pos+2^k)) := advance_known _ _ _ _ _ (by decide)
  have ex39 := Observed.RISCV64.execute_addi (prepared c.base 39 t7) _ (.Regidx 0) (.Regidx 12) (1) (0#64) rfl (put12 _ _)
  have value39 : (0#64) + sign_extend (m:=64) (1#12) = 1#64 := by decide +kernel
  erw [value39] at ex39
  let t8 := advanceRegister c.base 39 t7 .x12 (1#64)
  obtain ⟨h39,l8⟩ := l7.writeReg (j:=40) e .x12 (1#64) rfl (by decide) rfl ex39
  have edge39 : Recorded c (event c.base 39) t7 t8 := h39.recorded rfl
  have at8_12 : t8.regs.get? .x12 = some (1#64) := advance_known _ _ _ _ _ (by decide)
  have ex40 := execute_slli (prepared c.base 40 t8) _ (.Regidx 12) (.Regidx 12) (1#64) (reg12 _ _ ((prepare_read (by decide)).trans at8_12)) (put12 _ _)
  let t9 := advanceRegister c.base 40 t8 .x12 (4294967296#64)
  obtain ⟨h40,l9⟩ := l8.writeReg (j:=41) e .x12 (4294967296#64) rfl (by decide) rfl ex40
  have edge40 : Recorded c (event c.base 40) t8 t9 := h40.recorded rfl
  have at9_12 : t9.regs.get? .x12 = some (4294967296#64) := advance_known _ _ _ _ _ (by decide)
  have at9_13 : t9.regs.get? .x13 = some (word k) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded,redirected,store_other]
    exact at2_13
  have ex41 := Observed.RISCV64.execute_add (prepared c.base 41 t9) _ (.Regidx 13) (.Regidx 12) (.Regidx 12)
    (4294967296#64) (word k) (reg12 _ _ ((prepare_read (by decide)).trans at9_12)) (reg13 _ _ ((prepare_read (by decide)).trans at9_13)) (put12 _ _)
  let t10 := advanceRegister c.base 41 t9 .x12 (freeTag k)
  obtain ⟨h41,l10⟩ := l9.writeReg (j:=42) e .x12 (freeTag k) rfl (by decide) rfl ex41
  have edge41 : Recorded c (event c.base 41) t9 t10 := h41.recorded rfl
  have at10_12 : t10.regs.get? .x12 = some (freeTag k) := advance_known _ _ _ _ _ (by decide)
  have at10_6 : t10.regs.get? .x6 = some (c.state+word (c.q.start+pos+2^k)) := by
    simp (disch := decide) only [t10,t9,t8,advance_other,proceeded,redirected,store_other]
    exact at7_6
  have eq42 : (c.state+word (c.q.start+pos+2^k)) + 0#64 = c.state+word (c.q.start+pos+2^k) := by rw [BitVec.add_zero]
  let t11 := storeAdvanced p c.base 42 t10 (c.state+word (c.q.start+pos+2^k)) (freeTag k)
  obtain ⟨h42,l11⟩ := l10.store (j:=43) (ptr:=(c.state+word (c.q.start+pos+2^k))) (a:=c.state+word (c.q.start+pos+2^k)) (word:=(freeTag k))
    e (.Regidx 12) (.Regidx 6) 0 rfl (writeSlot (sa)) (aligned_offset _ (c.q.start+pos+2^k) e.stateAligned (sa).1) eq42
    (reg6 _ _ ((prepare_read (by decide)).trans at10_6)) (reg12 _ _ ((prepare_read (by decide)).trans at10_12)) rfl
  have edge42 : Recorded c (event c.base 42 (some (c.state+word (c.q.start+pos+2^k),8))) t10 t11 := by
    apply h42.recorded
    change event c.base 42 ((t10.regs.get? .x6).map (fun x => (x + 0#64,8))) = _
    rw [at10_6,Option.map_some,eq42]
  have at11_6 : t11.regs.get? .x6 = some (c.state+word (c.q.start+pos+2^k)) := by
    simp (disch := decide) only [t11,advance_other,proceeded,redirected,store_other]
    exact at10_6
  have eq43 : (c.state+word (c.q.start+pos+2^k)) + 8#64 = c.state+word (c.q.start+pos+2^k+8) := by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  have at11_7 : t11.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.nil
  let t12 := storeAdvanced p c.base 43 t11 (c.state+word (c.q.start+pos+2^k+8)) (nilLink)
  obtain ⟨h43,l12⟩ := l11.store (j:=44) (ptr:=(c.state+word (c.q.start+pos+2^k))) (a:=c.state+word (c.q.start+pos+2^k+8)) (word:=(nilLink))
    e (.Regidx 7) (.Regidx 6) 8 rfl (writeSlot (sb)) (aligned_offset _ (c.q.start+pos+2^k+8) e.stateAligned (sb).1) eq43
    (reg6 _ _ ((prepare_read (by decide)).trans at11_6)) (reg7 _ _ ((prepare_read (by decide)).trans at11_7)) rfl
  have edge43 : Recorded c (event c.base 43 (some (c.state+word (c.q.start+pos+2^k+8),8))) t11 t12 := by
    apply h43.recorded
    change event c.base 43 ((t11.regs.get? .x6).map (fun x => (x + 8#64,8))) = _
    rw [at11_6,Option.map_some,eq43]
  have at12_6 : t12.regs.get? .x6 = some (c.state+word (c.q.start+pos+2^k)) := by
    simp (disch := decide) only [t12,advance_other,proceeded,redirected,store_other]
    exact at11_6
  have eq44 : (c.state+word (c.q.start+pos+2^k)) + 16#64 = c.state+word (c.q.start+pos+2^k+16) := by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
  have at12_7 : t12.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t12,advance_other,proceeded,redirected,store_other]
    exact at11_7
  let t13 := storeAdvanced p c.base 44 t12 (c.state+word (c.q.start+pos+2^k+16)) (nilLink)
  obtain ⟨h44,l13⟩ := l12.store (j:=45) (ptr:=(c.state+word (c.q.start+pos+2^k))) (a:=c.state+word (c.q.start+pos+2^k+16)) (word:=(nilLink))
    e (.Regidx 7) (.Regidx 6) 16 rfl (writeSlot (sc)) (aligned_offset _ (c.q.start+pos+2^k+16) e.stateAligned (sc).1) eq44
    (reg6 _ _ ((prepare_read (by decide)).trans at12_6)) (reg7 _ _ ((prepare_read (by decide)).trans at12_7)) rfl
  have edge44 : Recorded c (event c.base 44 (some (c.state+word (c.q.start+pos+2^k+16),8))) t12 t13 := by
    apply h44.recorded
    change event c.base 44 ((t12.regs.get? .x6).map (fun x => (x + 16#64,8))) = _
    rw [at12_6,Option.map_some,eq44]
  let t14 := redirect c.base 45 32 t13
  obtain ⟨h45,l14⟩ := l13.taken (j:=32) e (jump45 e l13)
  have edge45 : Recorded c (event c.base 45) t13 t14 := h45.recorded rfl
  rw [edits,←Nat.add_assoc c.q.start pos (2^k)]
  simp only [applyEdits,List.foldl_cons,List.foldl_nil,List.cons_append,List.nil_append,List.append_nil,Option.elim,link,HeapFree.link,usage,HeapFree.usage,payload]
  have at14_10 : t14.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.state
  have at14_11 : t14.regs.get? .x11 = some (word (2^j)) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.req
  have at14_13 : t14.regs.get? .x13 = some (word k) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,advance_other,proceeded,redirected,store_other]
    exact at9_13
  have at14_14 : t14.regs.get? .x14 = some (word (2^k)) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,t9,t8,t7,advance_other,proceeded,redirected,store_other]
    exact at6_14
  have at14_15 : t14.regs.get? .x15 = some (c.state+word (head k)) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,t9,t8,t7,t6,advance_other,proceeded,redirected,store_other]
    exact at5_15
  have at14_16 : t14.regs.get? .x16 = some (word c.q.capacity) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact h.cap
  have at14_17 : t14.regs.get? .x17 = some (word pos) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,advance_other,proceeded,redirected,store_other]
    exact at4_17
  have at14_5 : t14.regs.get? .x5 = some (c.state+word (c.q.start+pos)) := by
    simp (disch := decide) only [t14,t13,t12,t11,t10,t9,t8,t7,advance_other,proceeded,redirected,store_other]
    exact at6_5
  have at14_7 : t14.regs.get? .x7 = some (nilLink) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected,store_other]
    exact at12_7
  exact ⟨t14,edge32 (edge33 (edge34 (edge35 (edge36 (edge37 (edge38 (edge39 (edge40 (edge41 (edge42 (edge43 (edge44 (edge45 (.done _)))))))))))))),⟨⟨l14,at14_10,at14_11,at14_13,at14_14,at14_15,at14_16⟩,at14_17,at14_5,at14_7,w4.same (u:=t14) rfl⟩,rfl⟩

end Libp2p.HeapAlloc.RISCV64
