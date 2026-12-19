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

theorem checkRun (e : Boundary c p s)
    (h : Frame c p s t 2 i j) (z : Data c p s t xs)
    (branch : word i < word c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j checkPath) u ∧
      (Frame c p s u 4 i j) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v12at0 : t.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m1 := advanceRegister c.base 2 t .x16 (word c.q.count)
  obtain ⟨edge0,l1⟩ := l0.load (j:=3) (ptr:=c.count) (a:=c.count) (word:=word c.q.count) e
    (.Regidx 12) (.Regidx 16) 0 .x16 (fun w => w) rfl (.count) (e.aligned _ _ (.count)) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans v12at0)) ((z.same (u:=t) rfl).transfer e).1 put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 2 (some (c.count,8))) t m1 := by
    apply edge0.recorded
    change event c.base 2 ((t.regs.get? .x12).map (fun v => (v + (0#64),8))) = _
    rw [v12at0]; simp
  have v14at1 : m1.regs.get? .x14 = some (word i) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v16at1 : m1.regs.get? .x16 = some (word c.q.count) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex1 := branch3 e l1 v14at1 v16at1
  have dec1 : ¬(¬(word i) < (word c.q.count)) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex1
  rw [if_neg dec1] at ex1
  let m2 := proceed c.base 3 m1
  obtain ⟨edge1,l2⟩ := l1.fall (j:=4) e rfl ex1
  refine ⟨m2,?_,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  · refine ⟨l2,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl
theorem checkOther (e : Boundary c p s)
    (h : Frame c p s t 2 i j) (z : Data c p s t xs)
    (branch : ¬(word i < word c.q.count))
    : ∃ u, Segment c.base c.caller t (phase c i j checkPath) u ∧
      (Frame c p s u 77 i j) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v12at0 : t.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m1 := advanceRegister c.base 2 t .x16 (word c.q.count)
  obtain ⟨edge0,l1⟩ := l0.load (j:=3) (ptr:=c.count) (a:=c.count) (word:=word c.q.count) e
    (.Regidx 12) (.Regidx 16) 0 .x16 (fun w => w) rfl (.count) (e.aligned _ _ (.count)) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans v12at0)) ((z.same (u:=t) rfl).transfer e).1 put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 2 (some (c.count,8))) t m1 := by
    apply edge0.recorded
    change event c.base 2 ((t.regs.get? .x12).map (fun v => (v + (0#64),8))) = _
    rw [v12at0]; simp
  have v14at1 : m1.regs.get? .x14 = some (word i) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v16at1 : m1.regs.get? .x16 = some (word c.q.count) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex1 := branch3 e l1 v14at1 v16at1
  have dec1 : ¬(word i) < (word c.q.count) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex1
  rw [if_pos dec1] at ex1
  let m2 := redirect c.base 3 77 m1
  obtain ⟨edge1,l2⟩ := l1.taken (j:=77) e ex1
  refine ⟨m2,?_,?_,?_⟩
  · exact obs0 (edge1.recorded rfl (.done _))
  · refine ⟨l2,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
