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

theorem memberRun (e : Boundary c p s)
    (h : Frame c p s t 18 i j) (z : Data c p s t xs)
    (branch : (c.q.rows i).membership &&& ((c.q.need ||| 1) &&& 255) = ((c.q.need ||| 1) &&& 255))
    (fit : i < c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j memberPath) u ∧
      (Frame c p s u 24 i j ∧ u.regs.get? .x16 = some ((c.q.rows i).membership)) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v11at0 : t.regs.get? .x11 = some (entry c.column c.q i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m1 := advanceRegister c.base 18 t .x16 ((c.q.rows i).membership)
  obtain ⟨edge0,l1⟩ := l0.load (j:=19) (ptr:=entry c.column c.q i) (a:=entry c.column c.q i) (word:=(c.q.rows i).membership) e
    (.Regidx 11) (.Regidx 16) 0 .x16 (fun w => w) rfl (.membership fit) (e.aligned _ _ (.membership fit)) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((z.same (u:=t) rfl).inputs e i fit).2.2.2.2.1 put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 18 (some (entry c.column c.q i,8))) t m1 := by
    apply edge0.recorded
    change event c.base 18 ((t.regs.get? .x11).map (fun v => (v + (0#64),8))) = _
    rw [v11at0]; simp
  have v12at1 : m1.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m2 := advanceRegister c.base 19 m1 .x17 (c.q.need)
  obtain ⟨edge1,l2⟩ := l1.load (j:=20) (ptr:=c.count) (a:=c.count + 16) (word:=c.q.need) e
    (.Regidx 12) (.Regidx 17) 16 .x17 (fun w => w) rfl (.need) (e.aligned _ _ (.need)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at1)) ((z.same (u:=m1) rfl).transfer e).2.2.1 put17 rfl (by decide) rfl
  have obs1 : Recorded c (event c.base 19 (some (c.count + 16,8))) m1 m2 := by
    apply edge1.recorded
    change event c.base 19 ((m1.regs.get? .x12).map (fun v => (v + (16#64),8))) = _
    rw [v12at1]; simp
  have v17at2 : m2.regs.get? .x17 = some (c.q.need) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := GSRpc.RISCV64.execute_ori (prepared c.base 20 m2) _ (.Regidx 17) (.Regidx 17) 1 _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at2)) (put17 _ _)
  let m3 := advanceRegister c.base 20 m2 .x17 ((c.q.need) ||| 1#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=21) e .x17 ((c.q.need) ||| 1#64) rfl (by decide) rfl ex2
  have v17at3 : m3.regs.get? .x17 = some ((c.q.need) ||| 1#64) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex3 := ShellSize.RISCV64.execute_andi (prepared c.base 21 m3) _ (.Regidx 17) (.Regidx 17) 255 _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at3)) (put17 _ _)
  let m4 := advanceRegister c.base 21 m3 .x17 (((c.q.need) ||| 1#64) &&& 255#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=22) e .x17 (((c.q.need) ||| 1#64) &&& 255#64) rfl (by decide) rfl ex3
  have v16at4 : m4.regs.get? .x16 = some ((c.q.rows i).membership) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v17at4 : m4.regs.get? .x17 = some (((c.q.need) ||| 1#64) &&& 255#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex4 := GossipOutReady.RISCV64.execute_and (prepared c.base 22 m4) _ (.Regidx 17) (.Regidx 16) (.Regidx 6) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at4)) (reg17 _ _ ((prepare_read (by decide)).trans v17at4)) (put6 _ _)
  let m5 := advanceRegister c.base 22 m4 .x6 (((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64))
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=23) e .x6 (((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64)) rfl (by decide) rfl ex4
  have v6at5 : m5.regs.get? .x6 = some (((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64)) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v17at5 : m5.regs.get? .x17 = some (((c.q.need) ||| 1#64) &&& 255#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex5 := branch23 e l5 v6at5 v17at5
  have dec5 : ¬((((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64)) ≠ (((c.q.need) ||| 1#64) &&& 255#64)) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex5
  rw [if_neg dec5] at ex5
  let m6 := proceed c.base 23 m5
  obtain ⟨edge5,l6⟩ := l5.fall (j:=24) e rfl ex5
  refine ⟨m6,?_,?_,?_⟩
  · exact obs0 (obs1 (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (.done _))))))
  · refine ⟨⟨l6,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl
theorem memberOther (e : Boundary c p s)
    (h : Frame c p s t 18 i j) (z : Data c p s t xs)
    (branch : ¬((c.q.rows i).membership &&& ((c.q.need ||| 1) &&& 255) = ((c.q.need ||| 1) &&& 255)))
    (fit : i < c.q.count)
    : ∃ u, Segment c.base c.caller t (phase c i j memberPath) u ∧
      (Frame c p s u 72 i j) ∧ Data c p s u xs := by
  obtain ⟨l0,old10,old11,old12,old13,old14,old15⟩ := h
  have v11at0 : t.regs.get? .x11 = some (entry c.column c.q i) := by
    simp (disch := decide) only [advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m1 := advanceRegister c.base 18 t .x16 ((c.q.rows i).membership)
  obtain ⟨edge0,l1⟩ := l0.load (j:=19) (ptr:=entry c.column c.q i) (a:=entry c.column c.q i) (word:=(c.q.rows i).membership) e
    (.Regidx 11) (.Regidx 16) 0 .x16 (fun w => w) rfl (.membership fit) (e.aligned _ _ (.membership fit)) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans v11at0)) ((z.same (u:=t) rfl).inputs e i fit).2.2.2.2.1 put16 rfl (by decide) rfl
  have obs0 : Recorded c (event c.base 18 (some (entry c.column c.q i,8))) t m1 := by
    apply edge0.recorded
    change event c.base 18 ((t.regs.get? .x11).map (fun v => (v + (0#64),8))) = _
    rw [v11at0]; simp
  have v12at1 : m1.regs.get? .x12 = some (c.count) := by
    simp (disch := decide) only [m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  let m2 := advanceRegister c.base 19 m1 .x17 (c.q.need)
  obtain ⟨edge1,l2⟩ := l1.load (j:=20) (ptr:=c.count) (a:=c.count + 16) (word:=c.q.need) e
    (.Regidx 12) (.Regidx 17) 16 .x17 (fun w => w) rfl (.need) (e.aligned _ _ (.need)) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans v12at1)) ((z.same (u:=m1) rfl).transfer e).2.2.1 put17 rfl (by decide) rfl
  have obs1 : Recorded c (event c.base 19 (some (c.count + 16,8))) m1 m2 := by
    apply edge1.recorded
    change event c.base 19 ((m1.regs.get? .x12).map (fun v => (v + (16#64),8))) = _
    rw [v12at1]; simp
  have v17at2 : m2.regs.get? .x17 = some (c.q.need) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex2 := GSRpc.RISCV64.execute_ori (prepared c.base 20 m2) _ (.Regidx 17) (.Regidx 17) 1 _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at2)) (put17 _ _)
  let m3 := advanceRegister c.base 20 m2 .x17 ((c.q.need) ||| 1#64)
  obtain ⟨edge2,l3⟩ := l2.writeReg (j:=21) e .x17 ((c.q.need) ||| 1#64) rfl (by decide) rfl ex2
  have v17at3 : m3.regs.get? .x17 = some ((c.q.need) ||| 1#64) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex3 := ShellSize.RISCV64.execute_andi (prepared c.base 21 m3) _ (.Regidx 17) (.Regidx 17) 255 _
    (reg17 _ _ ((prepare_read (by decide)).trans v17at3)) (put17 _ _)
  let m4 := advanceRegister c.base 21 m3 .x17 (((c.q.need) ||| 1#64) &&& 255#64)
  obtain ⟨edge3,l4⟩ := l3.writeReg (j:=22) e .x17 (((c.q.need) ||| 1#64) &&& 255#64) rfl (by decide) rfl ex3
  have v16at4 : m4.regs.get? .x16 = some ((c.q.rows i).membership) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v17at4 : m4.regs.get? .x17 = some (((c.q.need) ||| 1#64) &&& 255#64) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex4 := GossipOutReady.RISCV64.execute_and (prepared c.base 22 m4) _ (.Regidx 17) (.Regidx 16) (.Regidx 6) _ _
    (reg16 _ _ ((prepare_read (by decide)).trans v16at4)) (reg17 _ _ ((prepare_read (by decide)).trans v17at4)) (put6 _ _)
  let m5 := advanceRegister c.base 22 m4 .x6 (((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64))
  obtain ⟨edge4,l5⟩ := l4.writeReg (j:=23) e .x6 (((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64)) rfl (by decide) rfl ex4
  have v6at5 : m5.regs.get? .x6 = some (((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64)) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have v17at5 : m5.regs.get? .x17 = some (((c.q.need) ||| 1#64) &&& 255#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15]
  have ex5 := branch23 e l5 v6at5 v17at5
  have dec5 : (((c.q.rows i).membership) &&& (((c.q.need) ||| 1#64) &&& 255#64)) ≠ (((c.q.need) ||| 1#64) &&& 255#64) := by first | exact branch | exact Decidable.of_not_not branch | exact fun u => branch u | exact fun u => u branch
  dsimp only at ex5
  rw [if_pos dec5] at ex5
  let m6 := redirect c.base 23 72 m5
  obtain ⟨edge5,l6⟩ := l5.taken (j:=72) e ex5
  refine ⟨m6,?_,?_,?_⟩
  · exact obs0 (obs1 (edge2.recorded rfl (edge3.recorded rfl (edge4.recorded rfl (edge5.recorded rfl (.done _))))))
  · refine ⟨l6,?_,?_,?_,?_,?_,?_⟩
    all_goals simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,redirected,proceeded,old10,old11,old12,old13,old14,old15,Option.some.injEq,BitVec.add_zero,BitVec.zero_add,inc,peerNext,entry_next]
    all_goals first | rfl | simp [word,peer,entry,BitVec.add_assoc]
  · exact z.same rfl

end Libp2p.Candidates.RISCV64.OnBoard
