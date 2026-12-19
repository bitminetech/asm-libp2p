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

theorem timeRun (e : Boundary c p s)
    (h : Frame c p s t 30 i j) (z : Data c p s t xs)
    (branch : ¬c.q.now < (c.q.rows i).backoff)
    (fit : i < c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j timePath) u ∧
      (Frame c p s u 33 i j) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v11at0 : t.regs.get? .x11 = some (entry c.column c.q i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m1 := advanceRegister c.base 30 t .x16 ((c.q.rows i).backoff)
  obtain ⟨edge0,l1⟩ := l0.load (j:=31) (ptr:=entry c.column c.q i) (a:=entry c.column c.q i + 16) (word:=(c.q.rows i).backoff) e
    (.Regidx 11) (.Regidx 16) 16 .x16 (fun w => w) rfl (.backoff fit) (e.aligned _ _ (.backoff fit)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((z.same (u:=t) rfl).inputs e i fit).2.2.2.2.2 put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 30 (some (entry c.column c.q i + 16,8))) t m1 := by
    apply edge0.recorded
    change event c.base 30 ((t.regs.get? .x11).map (fun v => (v + (16#64),8))) = _
    rw [v11at0]; simp
  have v12at1 : m1.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m2 := advanceRegister c.base 31 m1 .x17 (c.q.now)
  obtain ⟨edge1,l2⟩ := l1.load (j:=32) (ptr:=c.count) (a:=c.count + 40) (word:=c.q.now) e
    (.Regidx 12) (.Regidx 17) 40 .x17 (fun w => w) rfl (.now) (e.aligned _ _ (.now)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at1)) ((z.same (u:=m1) rfl).transfer e).2.2.2.2.2 put17 rfl (by decide) rfl
  have obs1 : Recorded c (event c.base 31 (some (c.count + 40,8))) m1 m2 := by
    apply edge1.recorded
    change event c.base 31 ((m1.regs.get? .x12).map (fun v => (v + (40#64),8))) = _
    rw [v12at1]; simp
  have v17at2 : m2.regs.get? .x17 = some (c.q.now) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v16at2 : m2.regs.get? .x16 = some ((c.q.rows i).backoff) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := branch32 e l2 v17at2 v16at2
  have dec2 : ¬((c.q.now) < ((c.q.rows i).backoff)) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex2
  rw [if_neg dec2] at ex2
  let m3 := proceed c.base 32 m2
  obtain ⟨edge2,l3⟩ := l2.fall (j:=33) e rfl ex2
  refine ⟨m3,?_,?_,?_⟩
  · exact obs0 (obs1 (edge2.recorded rfl (.done _)))
  · refine ⟨l3,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl
theorem timeOther (e : Boundary c p s)
    (h : Frame c p s t 30 i j) (z : Data c p s t xs)
    (branch : ¬(¬c.q.now < (c.q.rows i).backoff))
    (fit : i < c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j timePath) u ∧
      (Frame c p s u 72 i j) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v11at0 : t.regs.get? .x11 = some (entry c.column c.q i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m1 := advanceRegister c.base 30 t .x16 ((c.q.rows i).backoff)
  obtain ⟨edge0,l1⟩ := l0.load (j:=31) (ptr:=entry c.column c.q i) (a:=entry c.column c.q i + 16) (word:=(c.q.rows i).backoff) e
    (.Regidx 11) (.Regidx 16) 16 .x16 (fun w => w) rfl (.backoff fit) (e.aligned _ _ (.backoff fit)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((z.same (u:=t) rfl).inputs e i fit).2.2.2.2.2 put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 30 (some (entry c.column c.q i + 16,8))) t m1 := by
    apply edge0.recorded
    change event c.base 30 ((t.regs.get? .x11).map (fun v => (v + (16#64),8))) = _
    rw [v11at0]; simp
  have v12at1 : m1.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m2 := advanceRegister c.base 31 m1 .x17 (c.q.now)
  obtain ⟨edge1,l2⟩ := l1.load (j:=32) (ptr:=c.count) (a:=c.count + 40) (word:=c.q.now) e
    (.Regidx 12) (.Regidx 17) 40 .x17 (fun w => w) rfl (.now) (e.aligned _ _ (.now)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at1)) ((z.same (u:=m1) rfl).transfer e).2.2.2.2.2 put17 rfl (by decide) rfl
  have obs1 : Recorded c (event c.base 31 (some (c.count + 40,8))) m1 m2 := by
    apply edge1.recorded
    change event c.base 31 ((m1.regs.get? .x12).map (fun v => (v + (40#64),8))) = _
    rw [v12at1]; simp
  have v17at2 : m2.regs.get? .x17 = some (c.q.now) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v16at2 : m2.regs.get? .x16 = some ((c.q.rows i).backoff) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := branch32 e l2 v17at2 v16at2
  have dec2 : (c.q.now) < ((c.q.rows i).backoff) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex2
  rw [if_pos dec2] at ex2
  let m3 := redirect c.base 32 72 m2
  obtain ⟨edge2,l3⟩ := l2.taken (j:=72) e ex2
  refine ⟨m3,?_,?_,?_⟩
  · exact obs0 (obs1 (edge2.recorded rfl (.done _)))
  · refine ⟨l3,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
