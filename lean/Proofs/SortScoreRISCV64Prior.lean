import Proofs.SortScoreRISCV64Flow
noncomputable section
namespace Libp2p.SortScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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

variable {xs : List Peer} {k l : Nat} {v : Peer}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat} {x y : Peer}

theorem priorRun (e : Boundary c p s)
    (h : AtPhase c p s t (.inner i (j+1) x)) (z : Data c p s t xs)
    (fit : j+1 < c.q.input.length) (found : xs[j]? = some y)
    (member : y ∈ c.q.input)
    : ∃ u, Segment c.base c.caller t (phase c j y priorPath) u ∧
      (AtOld c p s u 36 i j x (c.q.score y)) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13⟩,⟨old14,old15,old16⟩⟩ := h
  have v14at0 : t.regs.get? .x14 = some (word (j+1)) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex0 := branch27 e l0 v14at0
  have dec0 : ¬((word (j+1)) = (0#64)) := by intro h; have a : 0#64 < word (j+1) := word_lt (by omega : 0 < j+1) (by have := e.valid.capacity;omega); rw [h] at a;exact (by decide : ¬(0#64 < 0#64)) a
  dsimp only at ex0
  rw [if_neg dec0] at ex0
  let m1 := proceed c.base 27 t
  obtain ⟨edge0,l1⟩ := l0.fall (j:=28) e rfl ex0
  have v14at1 : m1.regs.get? .x14 = some (word (j+1)) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 28 m1) _ (.Regidx 14) (.Regidx 7) 4095 _
    (reg14 _ _ ((prepare_read (by decide)).trans v14at1)) (put7 _ _)
  erw [previous] at ex1
  let m2 := advanceRegister c.base 28 m1 .x7 (word j)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=29) e .x7 (word j) rfl (by decide) rfl ex1
  have v7at2 : m2.regs.get? .x7 = some (word j) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex2 := KeepOutbound.RISCV64.execute_slli2 (prepared c.base 29 m2) _ _ (.Regidx 7) (.Regidx 5)
    (reg7 _ _ ((prepare_read (by decide)).trans v7at2)) (put5 _ _)
  let m3 := advanceRegister c.base 29 m2 .x5 ((word j) <<< (2 : Nat))
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=30) e .x5 ((word j) <<< (2 : Nat)) rfl (by decide) rfl ex2
  have v10at3 : m3.regs.get? .x10 = some (c.list) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v5at3 : m3.regs.get? .x5 = some ((word j) <<< (2 : Nat)) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 30 m3) _ (.Regidx 5) (.Regidx 10) (.Regidx 5) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans v10at3)) (reg5 _ _ ((prepare_read (by decide)).trans v5at3)) (put5 _ _)
  rw [cellAddr] at ex3
  let m4 := advanceRegister c.base 30 m3 .x5 (cell c.list j)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=31) e .x5 (cell c.list j) rfl (by decide) rfl ex3
  have v5at4 : m4.regs.get? .x5 = some (cell c.list j) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m5 := advanceRegister c.base 31 m4 .x17 (y.setWidth 64)
  obtain ⟨edge4,l5⟩ := l4.loadPeerAt (j:=32) (k:=j) (v:=y) e
    (.Regidx 5) (.Regidx 17) .x17 (fun w => w) rfl (by omega)
    (reg5 _ _ ((prepare_read (by decide)).trans v5at4)) (z.contents _ _ found) put17 rfl (by decide) rfl
  have obs4 : Recorded c (event c.base 31 (some (cell c.list j,4))) m4 m5 := by
    apply edge4.recorded
    change event c.base 31 ((m4.regs.get? .x5).map (fun v => (v + (0#64),4))) = _
    rw [v5at4]; simp
  have ex5 := Observed.RISCV64.execute_addi (prepared c.base 32 m5) _ (.Regidx 0) (.Regidx 6) 184 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 32 m5) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex5
  let m6 := advanceRegister c.base 32 m5 .x6 (184#64)
  obtain ⟨edge5,l6⟩ := l5.writeReg (j:=33) e .x6 (184#64) rfl (by decide) rfl ex5
  have v17at6 : m6.regs.get? .x17 = some (y.setWidth 64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v6at6 : m6.regs.get? .x6 = some (184#64) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex6 := ShellSize.RISCV64.execute_multiply (prepared c.base 33 m6)
    (.Regidx 17) (.Regidx 6) (.Regidx 17) _ _ _ (reg17 _ _ ((prepare_read (by decide)).trans v17at6)) (reg6 _ _ ((prepare_read (by decide)).trans v6at6)) (put17 _ _)
  let m7 := advanceRegister c.base 33 m6 .x17 (y.setWidth 64 * 184#64)
  obtain ⟨edge6,l7⟩ := l6.writeReg (j:=34) e .x17 (y.setWidth 64 * 184#64) rfl (by decide) rfl ex6
  have v17at7 : m7.regs.get? .x17 = some (y.setWidth 64 * 184#64) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v12at7 : m7.regs.get? .x12 = some (c.table) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex7 := Observed.RISCV64.execute_add (prepared c.base 34 m7) _ (.Regidx 12) (.Regidx 17) (.Regidx 17) _ _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at7)) (reg12 _ _ ((prepare_read (by decide)).trans v12at7)) (put17 _ _)
  let m8 := advanceRegister c.base 34 m7 .x17 ((y.setWidth 64 * 184#64) + (c.table))
  obtain ⟨edge7,l8⟩ := l7.writeReg (j:=35) e .x17 ((y.setWidth 64 * 184#64) + (c.table)) rfl (by decide) rfl ex7
  have v17at8 : m8.regs.get? .x17 = some ((y.setWidth 64 * 184#64) + (c.table)) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m9 := advanceRegister c.base 35 m8 .x17 (c.q.score y)
  obtain ⟨edge8,l9⟩ := l8.load (j:=36) (ptr:=(y.setWidth 64 * 184#64) + (c.table)) (a:=field c.table y) (word:=c.q.score y) e
    (.Regidx 17) (.Regidx 17) 160 .x17 (fun w => w) rfl (.inl ⟨rfl,.inr ⟨y,member,rfl⟩⟩) (scoreAligned e _) (fieldOffset _ _)
    (reg17 _ _ ((prepare_read (by decide)).trans v17at8)) (Data.score e (z.same (u:=m8) rfl) member) put17 rfl (by decide) rfl
  have obs8 : Recorded c (event c.base 35 (some (field c.table y,8))) m8 m9 := by
    apply edge8.recorded
    change event c.base 35 ((m8.regs.get? .x17).map (fun v => (v + (160#64),8))) = _
    rw [v17at8]; simp [show ∀ (a : Peer) (b : Word), a.setWidth 64 * 184#64 + b + 160#64 = field b a from fieldOffset]
  refine ⟨m9,?_,?_,?_⟩
  · exact edge0.recorded rfl (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (obs4 (edge5.recorded rfl (edge6.recorded rfl (edge7.recorded rfl (obs8 (.done _)))))))))
  · refine ⟨⟨l9,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,AtPhase,AtOld,Carry,Common,AtNew,Option.some.injEq,BitVec.add_zero,BitVec.zero_add]
    all_goals first | exact (succWord i).symm | rfl | simp [word,BitVec.add_assoc,cellAddr,previous]
  · exact z.same rfl

end Libp2p.SortScore.RISCV64
