import Proofs.OnStreamResetRISCV64Setup
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem lookup (e : Boundary c p s) (l2 : Live c p s t 2)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state)
    (arg : t.regs.get? .x11 = some c.input) (m : t.mem = (saved c p s).mem) :
    ∃ u, Segment c.base c.caller t (probe c) u ∧ Ready c p s u := by
  let q := c.q.row
  have size := OnStreamClose.header_fits e.valid.table
  have data := savedData e
  rw [← sameRead p m] at data
  obtain ⟨handle,count,table,fields⟩ := data
  let t2 := t
  let t3 := advanceRegister c.base 2 t2 .x14 (q.handle)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.input) (a:=c.input+16) (word:=q.handle) e
    (.Regidx 11) (.Regidx 14) 16 .x14 id rfl ⟨rfl,.inl rfl⟩ (aligned_offset _ 16 e.inputAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans arg)) handle put14 rfl (by decide) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.input+16,8))) t2 t3 := by
    apply h2.recorded
    change event c.base 2 ((t2.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [arg]; rfl
  have v3 : t3.regs.get? .x14 = some (q.handle) := advance_known _ _ _ _ _ (by decide)
  let m3 := prepared c.base 3 t3
  have lhs3 := reg14 m3 _ ((prepare_read (by decide)).trans v3)
  have ex3 := Slot.RISCV64.execute_slli m3 _ (.Regidx 14) (.Regidx 15) _ lhs3 (put15 m3 _)
  let t4 := advanceRegister c.base 3 t3 .x15 (q.handle <<< (32 : Nat))
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x15 (q.handle <<< (32 : Nat)) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  have v4 : t4.regs.get? .x15 = some (q.handle <<< (32 : Nat)) := advance_known _ _ _ _ _ (by decide)
  let m4 := prepared c.base 4 t4
  have lhs4 := reg15 m4 _ ((prepare_read (by decide)).trans v4)
  have ex4 := Slot.RISCV64.execute_srli m4 _ (.Regidx 15) (.Regidx 15) _ lhs4 (put15 m4 _)
  rw [Slot.RISCV64.high_shift_low] at ex4
  let t5 := advanceRegister c.base 4 t4 .x15 (low32 q.handle)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x15 (low32 q.handle) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have v5 : t5.regs.get? .x15 = some (low32 q.handle) := advance_known _ _ _ _ _ (by decide)
  have r10at5 : t5.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t5,t4,t3,advance_other,proceeded]
    exact state
  let t6 := advanceRegister c.base 5 t5 .x16 (word q.streams.count)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.state) (a:=c.state+1320) (word:=word q.streams.count) e
    (.Regidx 10) (.Regidx 16) 1320 .x16 id rfl ⟨rfl,.inr (.inr ⟨1320,rfl,by omega,rfl⟩)⟩ (aligned_offset _ 1320 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at5)) count put16 rfl (by decide) rfl
  have edge5 : Recorded c (event c.base 5 (some (c.state+1320,8))) t5 t6 := by
    apply h5.recorded
    change event c.base 5 ((t5.regs.get? .x10).map (fun x => (x + 1320#64,8))) = _
    rw [r10at5]; rfl
  have v6 : t6.regs.get? .x16 = some (word q.streams.count) := advance_known _ _ _ _ _ (by decide)
  have r15at6 : t6.regs.get? .x15 = some (low32 q.handle) := by
    simp (disch := decide) only [t6,advance_other,proceeded]
    exact v5
  have r2at6 : t6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [t6,t5,t4,t3,advance_other,proceeded]
    exact sp
  have ex6 := branch6 e l6 r15at6 v6
  dsimp only [id] at ex6
  by_cases miss : ¬ ((low32 q.handle).toNat < (word q.streams.count).toNat)
  · have bad : ¬inTable q := miss
    rw [if_neg miss] at ex6
    obtain ⟨h6,jump⟩ := l6.taken (j:=28) e ex6
    have edge6 : Recorded c (event c.base 6) t6 (redirect c.base 6 28 t6) := h6.recorded rfl
    have absent : ¬found c.q := by simp [found,hit,← show q = c.q.row from rfl,bad]
    refine ⟨redirect c.base 6 28 t6,?_,(redirected _ _ _ _ _ (by decide) (by decide)).trans r2at6,m,?_⟩
    · simp only [probe,route,← show q = c.q.row from rfl,bad,if_true,if_false,List.append_nil,List.cons_append,List.nil_append]
      exact edge2 (edge3 (edge4 (edge5 (edge6 (.done _)))))
    rw [if_neg absent];exact jump
  have passed : (low32 q.handle).toNat < (word q.streams.count).toNat := Classical.byContradiction miss
  have g6 : inTable q := passed
  rw [if_pos passed] at ex6
  let t7 := proceed c.base 6 t6
  obtain ⟨h6,l7⟩ := l6.fall (j:=7) e rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  obtain ⟨vheader,vkind,vflags⟩ := fields g6
  have ex7 := Observed.RISCV64.execute_addi (prepared c.base 7 t7) _ (.Regidx 0) (.Regidx 16) 368 0 rfl (put16 _ _)
  let t8 := advanceRegister c.base 7 t7 .x16 (368#64)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x16 (368#64) rfl (by decide) rfl ex7
  have edge7 : Recorded c (event c.base 7) t7 t8 := h7.recorded rfl
  have v8 : t8.regs.get? .x16 = some (368#64) := advance_known _ _ _ _ _ (by decide)
  have r15at8 : t8.regs.get? .x15 = some (low32 q.handle) := by
    simp (disch := decide) only [t8,t7,t6,advance_other,proceeded]
    exact v5
  let m8 := prepared c.base 8 t8
  have lhs8 := reg15 m8 _ ((prepare_read (by decide)).trans r15at8)
  have rhs8 := reg16 m8 _ ((prepare_read (by decide)).trans v8)
  have ex8 := ShellSize.RISCV64.execute_multiply m8 (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _ lhs8 rhs8 (put15 m8 _)
  let t9 := advanceRegister c.base 8 t8 .x15 (low32 q.handle * 368#64)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x15 (low32 q.handle * 368#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have v9 : t9.regs.get? .x15 = some (low32 q.handle * 368#64) := advance_known _ _ _ _ _ (by decide)
  have r10at9 : t9.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact state
  let t10 := advanceRegister c.base 9 t9 .x16 (word q.streams.start)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.state) (a:=c.state+1312) (word:=word q.streams.start) e
    (.Regidx 10) (.Regidx 16) 1312 .x16 id rfl ⟨rfl,.inr (.inr ⟨1312,rfl,by omega,rfl⟩)⟩ (aligned_offset _ 1312 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at9)) table put16 rfl (by decide) rfl
  have edge9 : Recorded c (event c.base 9 (some (c.state+1312,8))) t9 t10 := by
    apply h9.recorded
    change event c.base 9 ((t9.regs.get? .x10).map (fun x => (x + 1312#64,8))) = _
    rw [r10at9]; rfl
  have v10 : t10.regs.get? .x16 = some (word q.streams.start) := advance_known _ _ _ _ _ (by decide)
  have r15at10 : t10.regs.get? .x15 = some (low32 q.handle * 368#64) := by
    simp (disch := decide) only [t10,advance_other,proceeded]
    exact v9
  let m10 := prepared c.base 10 t10
  have lhs10 := reg15 m10 _ ((prepare_read (by decide)).trans r15at10)
  have rhs10 := reg16 m10 _ ((prepare_read (by decide)).trans v10)
  have ex10 := ShellSize.RISCV64.execute_add m10 (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _ lhs10 rhs10 (put15 m10 _)
  rw [show low32 q.handle * 368#64 + word q.streams.start = word (slot q) from OnStreamClose.location_eq_rev q] at ex10
  let t11 := advanceRegister c.base 10 t10 .x15 (word (slot q))
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 (word (slot q)) rfl (by decide) rfl ex10
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  have v11 : t11.regs.get? .x15 = some (word (slot q)) := advance_known _ _ _ _ _ (by decide)
  have r10at11 : t11.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact state
  let m11 := prepared c.base 11 t11
  have lhs11 := reg10 m11 _ ((prepare_read (by decide)).trans r10at11)
  have rhs11 := reg15 m11 _ ((prepare_read (by decide)).trans v11)
  have ex11 := ShellSize.RISCV64.execute_add m11 (.Regidx 10) (.Regidx 15) (.Regidx 7) _ _ _ lhs11 rhs11 (put7 m11 _)
  let t12 := advanceRegister c.base 11 t11 .x7 (c.record)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x7 (c.record) rfl (by decide) rfl ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have v12 : t12.regs.get? .x7 = some (c.record) := advance_known _ _ _ _ _ (by decide)
  have field12 := field e g6 0 rfl (by decide)
  simp [word,StreamReset.word,HeapFree.word] at field12
  let t13 := advanceRegister c.base 12 t12 .x28 (header q)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.record) (a:=c.record) (word:=header q) e
    (.Regidx 7) (.Regidx 28) 0 .x28 id rfl field12.1 (field12.2) (BitVec.add_zero _)
    (reg7 _ _ ((prepare_read (by decide)).trans v12)) vheader put28 rfl (by decide) rfl
  have edge12 : Recorded c (event c.base 12 (some (c.record,8))) t12 t13 := by
    apply h12.recorded
    change event c.base 12 ((t12.regs.get? .x7).map (fun x => (x + 0#64,8))) = _
    rw [v12]; simp
  have v13 : t13.regs.get? .x28 = some (header q) := advance_known _ _ _ _ _ (by decide)
  let m13 := prepared c.base 13 t13
  have lhs13 := reg28 m13 _ ((prepare_read (by decide)).trans v13)
  have ex13 := Slot.RISCV64.execute_slli m13 _ (.Regidx 28) (.Regidx 5) _ lhs13 (put5 m13 _)
  let t14 := advanceRegister c.base 13 t13 .x5 (header q <<< (32 : Nat))
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x5 (header q <<< (32 : Nat)) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  have v14 : t14.regs.get? .x5 = some (header q <<< (32 : Nat)) := advance_known _ _ _ _ _ (by decide)
  let m14 := prepared c.base 14 t14
  have lhs14 := reg5 m14 _ ((prepare_read (by decide)).trans v14)
  have ex14 := Slot.RISCV64.execute_srli m14 _ (.Regidx 5) (.Regidx 5) _ lhs14 (put5 m14 _)
  rw [Slot.RISCV64.high_shift_low] at ex14
  let t15 := advanceRegister c.base 14 t14 .x5 (low32 (header q))
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (low32 (header q)) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have v15 : t15.regs.get? .x5 = some (low32 (header q)) := advance_known _ _ _ _ _ (by decide)
  have r14at15 : t15.regs.get? .x14 = some (q.handle) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,advance_other,proceeded]
    exact v3
  let m15 := prepared c.base 15 t15
  have lhs15 := reg14 m15 _ ((prepare_read (by decide)).trans r14at15)
  have ex15 := Slot.RISCV64.execute_srli m15 _ (.Regidx 14) (.Regidx 14) _ lhs15 (put14 m15 _)
  let t16 := advanceRegister c.base 15 t15 .x14 (high32 q.handle)
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x14 (high32 q.handle) rfl (by decide) rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have v16 : t16.regs.get? .x14 = some (high32 q.handle) := advance_known _ _ _ _ _ (by decide)
  have r5at16 : t16.regs.get? .x5 = some (low32 (header q)) := by
    simp (disch := decide) only [t16,advance_other,proceeded]
    exact v15
  have r2at16 : t16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact sp
  have ex16 := branch16 e l16 r5at16 v16
  dsimp only [id] at ex16
  by_cases miss : ¬ (low32 (header q) = high32 q.handle)
  · have bad : ¬matchesGeneration q := miss
    rw [if_neg miss] at ex16
    obtain ⟨h16,jump⟩ := l16.taken (j:=28) e ex16
    have edge16 : Recorded c (event c.base 16) t16 (redirect c.base 16 28 t16) := h16.recorded rfl
    have absent : ¬found c.q := by simp [found,hit,← show q = c.q.row from rfl,bad]
    refine ⟨redirect c.base 16 28 t16,?_,(redirected _ _ _ _ _ (by decide) (by decide)).trans r2at16,m,?_⟩
    · simp only [probe,route,← show q = c.q.row from rfl,g6,bad,if_true,if_false,List.append_nil,List.cons_append,List.nil_append]
      exact edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (.done _)))))))))))))))
    rw [if_neg absent];exact jump
  have passed : low32 (header q) = high32 q.handle := Classical.byContradiction miss
  have g16 : matchesGeneration q := passed
  rw [if_pos passed] at ex16
  let t17 := proceed c.base 16 t16
  obtain ⟨h16,l17⟩ := l16.fall (j:=17) e rfl ex16
  have edge16 : Recorded c (event c.base 16) t16 t17 := h16.recorded rfl
  have r28at17 : t17.regs.get? .x28 = some (header q) := by
    simp (disch := decide) only [t17,t16,t15,t14,advance_other,proceeded]
    exact v13
  let m17 := prepared c.base 17 t17
  have lhs17 := reg28 m17 _ ((prepare_read (by decide)).trans r28at17)
  have ex17 := Slot.RISCV64.execute_srli m17 _ (.Regidx 28) (.Regidx 28) _ lhs17 (put28 m17 _)
  let t18 := advanceRegister c.base 17 t17 .x28 (high32 (header q))
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x28 (high32 (header q)) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  have v18 : t18.regs.get? .x28 = some (high32 (header q)) := advance_known _ _ _ _ _ (by decide)
  have r2at18 : t18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact sp
  have ex18 := branch18 e l18 v18
  dsimp only [id] at ex18
  by_cases miss : ¬ (high32 (header q) ≠ 0#64)
  · have bad : ¬live q := miss
    rw [if_pos (Classical.byContradiction miss)] at ex18
    obtain ⟨h18,jump⟩ := l18.taken (j:=28) e ex18
    have edge18 : Recorded c (event c.base 18) t18 (redirect c.base 18 28 t18) := h18.recorded rfl
    have absent : ¬found c.q := by simp [found,hit,← show q = c.q.row from rfl,bad]
    refine ⟨redirect c.base 18 28 t18,?_,(redirected _ _ _ _ _ (by decide) (by decide)).trans r2at18,m,?_⟩
    · simp only [probe,route,← show q = c.q.row from rfl,g6,g16,bad,if_true,if_false,List.append_nil,List.cons_append,List.nil_append]
      exact edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (.done _)))))))))))))))))
    rw [if_neg absent];exact jump
  have passed : high32 (header q) ≠ 0#64 := Classical.byContradiction miss
  have g18 : live q := passed
  rw [if_neg passed] at ex18
  let t19 := proceed c.base 18 t18
  obtain ⟨h18,l19⟩ := l18.fall (j:=19) e rfl ex18
  have edge18 : Recorded c (event c.base 18) t18 t19 := h18.recorded rfl
  have r7at19 : t19.regs.get? .x7 = some (c.record) := by
    simp (disch := decide) only [t19,t18,t17,t16,t15,t14,t13,advance_other,proceeded]
    exact v12
  have field19 := field e g6 32 rfl (by decide)
  let t20 := advanceRegister c.base 19 t19 .x28 (kind q)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.record) (a:=c.record+32) (word:=kind q) e
    (.Regidx 7) (.Regidx 28) 32 .x28 id rfl field19.1 (field19.2) rfl
    (reg7 _ _ ((prepare_read (by decide)).trans r7at19)) vkind put28 rfl (by decide) rfl
  have edge19 : Recorded c (event c.base 19 (some (c.record+32,8))) t19 t20 := by
    apply h19.recorded
    change event c.base 19 ((t19.regs.get? .x7).map (fun x => (x + 32#64,8))) = _
    rw [r7at19]; rfl
  have v20 : t20.regs.get? .x28 = some (kind q) := advance_known _ _ _ _ _ (by decide)
  have ex20 := Observed.RISCV64.execute_addi (prepared c.base 20 t20) _ (.Regidx 0) (.Regidx 29) 3 0 rfl (put29 _ _)
  let t21 := advanceRegister c.base 20 t20 .x29 (3#64)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x29 (3#64) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t20 t21 := h20.recorded rfl
  have v21 : t21.regs.get? .x29 = some (3#64) := advance_known _ _ _ _ _ (by decide)
  have r28at21 : t21.regs.get? .x28 = some (kind q) := by
    simp (disch := decide) only [t21,advance_other,proceeded]
    exact v20
  have r2at21 : t21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact sp
  have ex21 := branch21 e l21 r28at21 v21
  dsimp only [id] at ex21
  by_cases miss : ¬ (kind q = 3#64)
  · have bad : ¬app q := miss
    rw [if_neg miss] at ex21
    obtain ⟨h21,jump⟩ := l21.taken (j:=28) e ex21
    have edge21 : Recorded c (event c.base 21) t21 (redirect c.base 21 28 t21) := h21.recorded rfl
    have absent : ¬found c.q := by simp [found,hit,← show q = c.q.row from rfl,bad]
    refine ⟨redirect c.base 21 28 t21,?_,(redirected _ _ _ _ _ (by decide) (by decide)).trans r2at21,m,?_⟩
    · simp only [probe,route,← show q = c.q.row from rfl,g6,g16,g18,bad,if_true,if_false,List.append_nil,List.cons_append,List.nil_append]
      exact edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (.done _))))))))))))))))))))
    rw [if_neg absent];exact jump
  have passed : kind q = 3#64 := Classical.byContradiction miss
  have g21 : app q := passed
  rw [if_pos passed] at ex21
  let t22 := proceed c.base 21 t21
  obtain ⟨h21,l22⟩ := l21.fall (j:=22) e rfl ex21
  have edge21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  have r7at22 : t22.regs.get? .x7 = some (c.record) := by
    simp (disch := decide) only [t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,advance_other,proceeded]
    exact v12
  have field22 := field e g6 24 rfl (by decide)
  let t23 := advanceRegister c.base 22 t22 .x28 (flags q)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.record) (a:=c.record+24) (word:=flags q) e
    (.Regidx 7) (.Regidx 28) 24 .x28 id rfl field22.1 (field22.2) rfl
    (reg7 _ _ ((prepare_read (by decide)).trans r7at22)) vflags put28 rfl (by decide) rfl
  have edge22 : Recorded c (event c.base 22 (some (c.record+24,8))) t22 t23 := by
    apply h22.recorded
    change event c.base 22 ((t22.regs.get? .x7).map (fun x => (x + 24#64,8))) = _
    rw [r7at22]; rfl
  have v23 : t23.regs.get? .x28 = some (flags q) := advance_known _ _ _ _ _ (by decide)
  let m23 := prepared c.base 23 t23
  have lhs23 := reg28 m23 _ ((prepare_read (by decide)).trans v23)
  have ex23 := ShellSize.RISCV64.execute_andi m23 _ (.Regidx 28) (.Regidx 29) 128 _ lhs23 (put29 m23 _)
  let t24 := advanceRegister c.base 23 t23 .x29 (flags q &&& 128#64)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x29 (flags q &&& 128#64) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t23 t24 := h23.recorded rfl
  have v24 : t24.regs.get? .x29 = some (flags q &&& 128#64) := advance_known _ _ _ _ _ (by decide)
  have r2at24 : t24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [t24,t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact sp
  have ex24 := branch24 e l24 v24
  dsimp only [id] at ex24
  by_cases miss : ¬ (flags q &&& 128#64 ≠ 0#64)
  · have bad : ¬visible q := fun h => miss ((OnStreamClose.testedReport _).mpr h)
    rw [if_pos (Classical.byContradiction miss)] at ex24
    obtain ⟨h24,jump⟩ := l24.taken (j:=28) e ex24
    have edge24 : Recorded c (event c.base 24) t24 (redirect c.base 24 28 t24) := h24.recorded rfl
    have absent : ¬found c.q := by simp [found,hit,← show q = c.q.row from rfl,bad]
    refine ⟨redirect c.base 24 28 t24,?_,(redirected _ _ _ _ _ (by decide) (by decide)).trans r2at24,m,?_⟩
    · simp only [probe,route,← show q = c.q.row from rfl,g6,g16,g18,g21,bad,if_true,if_false,List.append_nil,List.cons_append,List.nil_append]
      exact edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (.done _)))))))))))))))))))))))
    rw [if_neg absent];exact jump
  have passed : flags q &&& 128#64 ≠ 0#64 := Classical.byContradiction miss
  have g24 : visible q := (OnStreamClose.testedReport _).mp passed
  rw [if_neg passed] at ex24
  let t25 := proceed c.base 24 t24
  obtain ⟨h24,l25⟩ := l24.fall (j:=25) e rfl ex24
  have edge24 : Recorded c (event c.base 24) t24 t25 := h24.recorded rfl
  have r2at25 : t25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [t25,t24,t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact sp
  have r10at25 : t25.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t25,t24,t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,t10,t9,t8,t7,t6,t5,t4,t3,advance_other,proceeded]
    exact state
  have r15at25 : t25.regs.get? .x15 = some (word (slot q)) := by
    simp (disch := decide) only [t25,t24,t23,t22,t21,t20,t19,t18,t17,t16,t15,t14,t13,t12,advance_other,proceeded]
    exact v11
  have ok : found c.q := ⟨g6,g16,g18,g21,g24⟩
  refine ⟨t25,?_,r2at25,m,?_⟩
  · simp only [probe,route,← show q = c.q.row from rfl,g6,g16,g18,g21,g24,if_true,if_false,List.append_nil,List.cons_append,List.nil_append]
    exact edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (edge20 (edge21 (edge22 (edge23 (edge24 (.done _)))))))))))))))))))))))
  rw [if_pos ok];exact ⟨l25,r10at25,r15at25⟩

end Libp2p.OnStreamReset.RISCV64
