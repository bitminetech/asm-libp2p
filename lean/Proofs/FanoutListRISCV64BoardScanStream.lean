import Proofs.FanoutListRISCV64BoardFlow
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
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

variable {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat}

theorem streamRun (e : Boundary c p s)
    (h : Frame c p s t 10 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).flags)) (z : Data c p s t xs)
    (branch : (c.q.rows i).stream ≠ -1)
    (fit : i < c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j streamPath) u ∧
      (Frame c p s u 13 i j ∧ u.regs.get? .x16 = some ((c.q.rows i).flags)) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have v10at0 : t.regs.get? .x10 = some (peer c.table i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m1 := advanceRegister c.base 10 t .x17 ((c.q.rows i).stream)
  obtain ⟨edge0,l1⟩ := l0.load (j:=11) (ptr:=peer c.table i) (a:=peer c.table i + 80) (word:=(c.q.rows i).stream) e
    (.Regidx 10) (.Regidx 17) 80 .x17 (fun w => w) rfl (.stream fit) (e.aligned _ _ (.stream fit)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans v10at0)) ((z.same (u:=t) rfl).inputs e i fit).2.2.1 put17 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 10 (some (peer c.table i + 80,8))) t m1 := by
    apply edge0.recorded
    change event c.base 10 ((t.regs.get? .x10).map (fun v => (v + (80#64),8))) = _
    rw [v10at0]; simp
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 11 m1) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 11 m1) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 11 m1 .x6 (18446744073709551615#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=12) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex1
  have v17at2 : m2.regs.get? .x17 = some ((c.q.rows i).stream) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v6at2 : m2.regs.get? .x6 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex2 := branch12 e l2 v17at2 v6at2
  have dec2 : ¬(((c.q.rows i).stream) = (18446744073709551615#64)) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex2
  rw [if_neg dec2] at ex2
  let m3 := proceed c.base 12 m2
  obtain ⟨edge2,l3⟩ := l2.fall (j:=13) e rfl ex2
  refine ⟨m3,?_,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (.done _)))
  · refine ⟨⟨l3,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl
theorem streamOther (e : Boundary c p s)
    (h : Frame c p s t 10 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).flags)) (z : Data c p s t xs)
    (branch : ¬((c.q.rows i).stream ≠ -1))
    (fit : i < c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j streamPath) u ∧
      (Frame c p s u 72 i j) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have v10at0 : t.regs.get? .x10 = some (peer c.table i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m1 := advanceRegister c.base 10 t .x17 ((c.q.rows i).stream)
  obtain ⟨edge0,l1⟩ := l0.load (j:=11) (ptr:=peer c.table i) (a:=peer c.table i + 80) (word:=(c.q.rows i).stream) e
    (.Regidx 10) (.Regidx 17) 80 .x17 (fun w => w) rfl (.stream fit) (e.aligned _ _ (.stream fit)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans v10at0)) ((z.same (u:=t) rfl).inputs e i fit).2.2.1 put17 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 10 (some (peer c.table i + 80,8))) t m1 := by
    apply edge0.recorded
    change event c.base 10 ((t.regs.get? .x10).map (fun v => (v + (80#64),8))) = _
    rw [v10at0]; simp
  have ex1 := Observed.RISCV64.execute_addi (prepared c.base 11 m1) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 11 m1) = .ok 0#64 _ from rfl) (put6 _ _)
  rw [BitVec.zero_add] at ex1
  let m2 := advanceRegister c.base 11 m1 .x6 (18446744073709551615#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=12) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex1
  have v17at2 : m2.regs.get? .x17 = some ((c.q.rows i).stream) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v6at2 : m2.regs.get? .x6 = some (18446744073709551615#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex2 := branch12 e l2 v17at2 v6at2
  have dec2 : ((c.q.rows i).stream) = (18446744073709551615#64) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex2
  rw [if_pos dec2] at ex2
  let m3 := redirect c.base 12 72 m2
  obtain ⟨edge2,l3⟩ := l2.taken (j:=72) e ex2
  refine ⟨m3,?_,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (.done _)))
  · refine ⟨l3,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
