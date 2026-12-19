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

theorem refuseRun (e : Boundary c p s)
    (h : Frame c p s t 24 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).membership)) (z : Data c p s t xs)
    (branch : (c.q.rows i).membership &&& (c.q.refuse &&& 255) = 0)
    : ∃ u, Segment c.base c.caller t (phase c i j refusePath) u ∧
      (Frame c p s u 28 i j ∧ u.regs.get? .x17 = some (c.q.refuse)) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have v12at0 : t.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m1 := advanceRegister c.base 24 t .x17 (c.q.refuse)
  obtain ⟨edge0,l1⟩ := l0.load (j:=25) (ptr:=c.count) (a:=c.count + 24) (word:=c.q.refuse) e
    (.Regidx 12) (.Regidx 17) 24 .x17 (fun w => w) rfl (.refuse) (e.aligned _ _ (.refuse)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at0)) ((z.same (u:=t) rfl).transfer e).2.2.2.1 put17 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 24 (some (c.count + 24,8))) t m1 := by
    apply edge0.recorded
    change event c.base 24 ((t.regs.get? .x12).map (fun v => (v + (24#64),8))) = _
    rw [v12at0]; simp
  have v17at1 : m1.regs.get? .x17 = some (c.q.refuse) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex1 := ShellSize.RISCV64.execute_andi (prepared c.base 25 m1) _ (.Regidx 17) (.Regidx 6) 255 _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at1)) (put6 _ _)
  let m2 := advanceRegister c.base 25 m1 .x6 ((c.q.refuse) &&& 255#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=26) e .x6 ((c.q.refuse) &&& 255#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some ((c.q.rows i).membership) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v6at2 : m2.regs.get? .x6 = some ((c.q.refuse) &&& 255#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex2 := GossipOutReady.RISCV64.execute_and (prepared c.base 26 m2) _ (.Regidx 6) (.Regidx 16) (.Regidx 6) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) (reg6 _ _ ((prepare_read (by decide)).trans v6at2)) (put6 _ _)
  let m3 := advanceRegister c.base 26 m2 .x6 (((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64))
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=27) e .x6 (((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64)) rfl (by decide) rfl ex2
  have v6at3 : m3.regs.get? .x6 = some (((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64)) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex3 := branch27 e l3 v6at3
  have dec3 : ¬((((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64)) ≠ (0#64)) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex3
  rw [if_neg dec3] at ex3
  let m4 := proceed c.base 27 m3
  obtain ⟨edge3,l4⟩ := l3.fall (j:=28) e rfl ex3
  refine ⟨m4,?_,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (.done _))))
  · refine ⟨⟨l4,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl
theorem refuseOther (e : Boundary c p s)
    (h : Frame c p s t 24 i j ∧ t.regs.get? .x16 = some ((c.q.rows i).membership)) (z : Data c p s t xs)
    (branch : ¬((c.q.rows i).membership &&& (c.q.refuse &&& 255) = 0))
    : ∃ u, Segment c.base c.caller t (phase c i j refusePath) u ∧
      (Frame c p s u 72 i j) ∧ Data c p s u xs := by
  obtain ⟨⟨l0,old10,old11,old12,old13,old14,old15⟩,old16⟩ := h
  have v12at0 : t.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  let m1 := advanceRegister c.base 24 t .x17 (c.q.refuse)
  obtain ⟨edge0,l1⟩ := l0.load (j:=25) (ptr:=c.count) (a:=c.count + 24) (word:=c.q.refuse) e
    (.Regidx 12) (.Regidx 17) 24 .x17 (fun w => w) rfl (.refuse) (e.aligned _ _ (.refuse)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at0)) ((z.same (u:=t) rfl).transfer e).2.2.2.1 put17 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 24 (some (c.count + 24,8))) t m1 := by
    apply edge0.recorded
    change event c.base 24 ((t.regs.get? .x12).map (fun v => (v + (24#64),8))) = _
    rw [v12at0]; simp
  have v17at1 : m1.regs.get? .x17 = some (c.q.refuse) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex1 := ShellSize.RISCV64.execute_andi (prepared c.base 25 m1) _ (.Regidx 17) (.Regidx 6) 255 _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at1)) (put6 _ _)
  let m2 := advanceRegister c.base 25 m1 .x6 ((c.q.refuse) &&& 255#64)
  obtain ⟨edge1,l2⟩ := l1.writeReg (j:=26) e .x6 ((c.q.refuse) &&& 255#64) rfl (by decide) rfl ex1
  have v16at2 : m2.regs.get? .x16 = some ((c.q.rows i).membership) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have v6at2 : m2.regs.get? .x6 = some ((c.q.refuse) &&& 255#64) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex2 := GossipOutReady.RISCV64.execute_and (prepared c.base 26 m2) _ (.Regidx 6) (.Regidx 16) (.Regidx 6) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at2)) (reg6 _ _ ((prepare_read (by decide)).trans v6at2)) (put6 _ _)
  let m3 := advanceRegister c.base 26 m2 .x6 (((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64))
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=27) e .x6 (((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64)) rfl (by decide) rfl ex2
  have v6at3 : m3.regs.get? .x6 = some (((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64)) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16]
  have ex3 := branch27 e l3 v6at3
  have dec3 : (((c.q.rows i).membership) &&& ((c.q.refuse) &&& 255#64)) ≠ (0#64) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex3
  rw [if_pos dec3] at ex3
  let m4 := redirect c.base 27 72 m3
  obtain ⟨edge3,l4⟩ := l3.taken (j:=72) e ex3
  refine ⟨m4,?_,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (edge2.recorded rfl (edge3.recorded rfl (.done _))))
  · refine ⟨l4,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,old16,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
