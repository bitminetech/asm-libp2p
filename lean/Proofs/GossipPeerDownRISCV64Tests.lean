import Proofs.GossipPeerDownRISCV64Flow
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {cell topic count : Word} {row : Row}

theorem empty (e : Boundary c p s)
    (l15 : Live c p s t 15) (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t cell topic count)
    (test : count = 0#64)
    : ∃ u, Segment c.base c.caller t (testCount c) u ∧ Live c p s u 55 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem ∧ controls u = controls t := by
  let m15 := t
  have p15_2 : m15.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok15 : c.readable (c.frame+24) 8 := (canRead (.inl (.inr (.inr (.inl rfl)))))
  have value15 : loadWord p m15 (c.frame+24) = count := by
    exact slots.left
  let m16 := advanceRegister c.base 15 m15 .x5 (count)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+24) (word:=count) e
    (.Regidx 2) (.Regidx 5) 24 .x5 id rfl ok15 (e.aligned _ ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p15_2)) value15 put5 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+24,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p15_2]; rfl
  have branch : m16.regs.get? .x5 = some (count) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have run := (stepBranch (j:=55) (k:=17) e l16 156 (.Regidx 5) (.Regidx 0)
    .BEQ (count) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BEQ (count) 0#64 = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,test]
  rw [cond,if_pos rfl] at run
  let m17 := redirect c.base 16 55 m16
  obtain ⟨edge,done⟩ := l16.taken (j:=55) e run
  have r16 : Recorded c (event c.base 16) m16 m17 := edge.recorded rfl
  refine ⟨m17,(r15 (r16 (.done _))),done,?_,rfl,?_⟩
  all_goals simp (disch := decide) only [controls,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,sp]

theorem more (e : Boundary c p s)
    (l15 : Live c p s t 15) (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t cell topic count)
    (test : count ≠ 0#64)
    : ∃ u, Segment c.base c.caller t (testCount c) u ∧ Live c p s u 17 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem ∧ controls u = controls t := by
  let m15 := t
  have p15_2 : m15.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok15 : c.readable (c.frame+24) 8 := (canRead (.inl (.inr (.inr (.inl rfl)))))
  have value15 : loadWord p m15 (c.frame+24) = count := by
    exact slots.left
  let m16 := advanceRegister c.base 15 m15 .x5 (count)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+24) (word:=count) e
    (.Regidx 2) (.Regidx 5) 24 .x5 id rfl ok15 (e.aligned _ ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p15_2)) value15 put5 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+24,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p15_2]; rfl
  have branch : m16.regs.get? .x5 = some (count) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have run := (stepBranch (j:=55) (k:=17) e l16 156 (.Regidx 5) (.Regidx 0)
    .BEQ (count) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BEQ (count) 0#64 = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,test]
  rw [cond,if_neg (by decide : ¬false = true)] at run
  let m17 := proceed c.base 16 m16
  obtain ⟨edge,done⟩ := l16.fall (j:=17) e rfl run
  have r16 : Recorded c (event c.base 16) m16 m17 := edge.recorded rfl
  refine ⟨m17,(r15 (r16 (.done _))),done,?_,rfl,?_⟩
  all_goals simp (disch := decide) only [controls,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,sp]

theorem unused (e : Boundary c p s)
    (l17 : Live c p s t 17) (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t cell topic count)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (loadWord p t) cell topic row)
    (test : row.leave.departure.used = 0#64)
    : ∃ u, Segment c.base c.caller t (testUsed c topic) u ∧ Live c p s u 47 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem ∧ controls u = controls t ∧
      u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic := by
  let m17 := t
  have p17_2 : m17.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok17 : c.readable (c.frame+32) 8 := (canRead (.inl (.inr (.inr (.inr (.inl rfl))))))
  have value17 : loadWord p m17 (c.frame+32) = cell := by
    exact slots.cellAt
  let m18 := advanceRegister c.base 17 m17 .x10 (cell)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.frame) (a:=c.frame+32) (word:=cell) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok17 (e.aligned _ ok17) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p17_2)) value17 put10 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+32,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p17_2]; rfl
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok18 : c.readable (c.frame+40) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have value18 : loadWord p m18 (c.frame+40) = topic := by
    exact slots.topicAt
  let m19 := advanceRegister c.base 18 m18 .x11 (topic)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+40) (word:=topic) e
    (.Regidx 2) (.Regidx 11) 40 .x11 id rfl ok18 (e.aligned _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) value18 put11 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+40,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p18_2]; rfl
  have p19_11 : m19.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok19 : c.readable (topic) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value19 : loadWord p m19 (topic) = row.leave.departure.used := by
    exact fields.mesh.fields.used
  let m20 := advanceRegister c.base 19 m19 .x5 (row.leave.departure.used)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=topic) (a:=topic) (word:=row.leave.departure.used) e
    (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ok19 (e.aligned _ ok19) (by change topic + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p19_11)) value19 put5 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (topic,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p19_11]; simp
  have branch : m20.regs.get? .x5 = some (row.leave.departure.used) := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have run := (stepBranch (j:=47) (k:=21) e l20 108 (.Regidx 5) (.Regidx 0)
    .BEQ (row.leave.departure.used) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BEQ (row.leave.departure.used) 0#64 = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,test]
  rw [cond,if_pos rfl] at run
  let m21 := redirect c.base 20 47 m20
  obtain ⟨edge,done⟩ := l20.taken (j:=47) e run
  have r20 : Recorded c (event c.base 20) m20 m21 := edge.recorded rfl
  refine ⟨m21,(r17 (r18 (r19 (r20 (.done _))))),done,?_,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]

theorem occupied (e : Boundary c p s)
    (l17 : Live c p s t 17) (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t cell topic count)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (loadWord p t) cell topic row)
    (test : row.leave.departure.used ≠ 0#64)
    : ∃ u, Segment c.base c.caller t (testUsed c topic) u ∧ Live c p s u 21 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem ∧ controls u = controls t ∧
      u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic := by
  let m17 := t
  have p17_2 : m17.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok17 : c.readable (c.frame+32) 8 := (canRead (.inl (.inr (.inr (.inr (.inl rfl))))))
  have value17 : loadWord p m17 (c.frame+32) = cell := by
    exact slots.cellAt
  let m18 := advanceRegister c.base 17 m17 .x10 (cell)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.frame) (a:=c.frame+32) (word:=cell) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok17 (e.aligned _ ok17) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p17_2)) value17 put10 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+32,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p17_2]; rfl
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok18 : c.readable (c.frame+40) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have value18 : loadWord p m18 (c.frame+40) = topic := by
    exact slots.topicAt
  let m19 := advanceRegister c.base 18 m18 .x11 (topic)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+40) (word:=topic) e
    (.Regidx 2) (.Regidx 11) 40 .x11 id rfl ok18 (e.aligned _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) value18 put11 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+40,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p18_2]; rfl
  have p19_11 : m19.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok19 : c.readable (topic) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value19 : loadWord p m19 (topic) = row.leave.departure.used := by
    exact fields.mesh.fields.used
  let m20 := advanceRegister c.base 19 m19 .x5 (row.leave.departure.used)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=topic) (a:=topic) (word:=row.leave.departure.used) e
    (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ok19 (e.aligned _ ok19) (by change topic + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p19_11)) value19 put5 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (topic,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p19_11]; simp
  have branch : m20.regs.get? .x5 = some (row.leave.departure.used) := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have run := (stepBranch (j:=47) (k:=21) e l20 108 (.Regidx 5) (.Regidx 0)
    .BEQ (row.leave.departure.used) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BEQ (row.leave.departure.used) 0#64 = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,test]
  rw [cond,if_neg (by decide : ¬false = true)] at run
  let m21 := proceed c.base 20 m20
  obtain ⟨edge,done⟩ := l20.fall (j:=21) e rfl run
  have r20 : Recorded c (event c.base 20) m20 m21 := edge.recorded rfl
  refine ⟨m21,(r17 (r18 (r19 (r20 (.done _))))),done,?_,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]

theorem outsideMesh (e : Boundary c p s)
    (l21 : Live c p s t 21) (sp : t.regs.get? .x2 = some c.frame)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (loadWord p t) cell topic row)
    (cellAt : t.regs.get? .x10 = some cell) (topicAt : t.regs.get? .x11 = some topic)
    (test : row.leave.departure.member &&& 2#64 = 0#64)
    : ∃ u, Segment c.base c.caller t (testJoined c cell) u ∧ Live c p s u 29 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem ∧ controls u = controls t ∧
      u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic := by
  let m21 := t
  have p21_10 : m21.regs.get? .x10 = some (cell) := by
    simp (disch := decide) only [m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok21 : c.readable (cell) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value21 : loadWord p m21 (cell) = row.leave.departure.member := by
    exact fields.mesh.fields.member
  let m22 := advanceRegister c.base 21 m21 .x5 (row.leave.departure.member)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=cell) (a:=cell) (word:=row.leave.departure.member) e
    (.Regidx 10) (.Regidx 5) 0 .x5 id rfl ok21 (e.aligned _ ok21) (by change cell + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p21_10)) value21 put5 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (cell,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p21_10]; simp
  have p22_5 : m22.regs.get? .x5 = some (row.leave.departure.member) := by
    simp (disch := decide) only [m22,m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex22 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 22 m22) _ (.Regidx 5) (.Regidx 5) .ANDI (row.leave.departure.member) 2
    (reg5 _ _ ((prepare_read (by decide)).trans p22_5)) (put5 _ _)
  let m23 := advanceRegister c.base 22 m22 .x5 (row.leave.departure.member &&& 2#64)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x5 (row.leave.departure.member &&& 2#64) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have branch : m23.regs.get? .x5 = some (row.leave.departure.member &&& 2#64) := by
    simp (disch := decide) only [m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have run := (stepBranch (j:=29) (k:=24) e l23 24 (.Regidx 5) (.Regidx 0)
    .BEQ (row.leave.departure.member &&& 2#64) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BEQ (row.leave.departure.member &&& 2#64) 0#64 = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,test]
  rw [cond,if_pos rfl] at run
  let m24 := redirect c.base 23 29 m23
  obtain ⟨edge,done⟩ := l23.taken (j:=29) e run
  have r23 : Recorded c (event c.base 23) m23 m24 := edge.recorded rfl
  refine ⟨m24,(r21 (r22 (r23 (.done _)))),done,?_,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]

theorem insideMesh (e : Boundary c p s)
    (l21 : Live c p s t 21) (sp : t.regs.get? .x2 = some c.frame)
    (occ : c.a.atRow cell topic row) (fields : Fields c.a (loadWord p t) cell topic row)
    (cellAt : t.regs.get? .x10 = some cell) (topicAt : t.regs.get? .x11 = some topic)
    (test : row.leave.departure.member &&& 2#64 ≠ 0#64)
    : ∃ u, Segment c.base c.caller t (testJoined c cell) u ∧ Live c p s u 24 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem ∧ controls u = controls t ∧
      u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic := by
  let m21 := t
  have p21_10 : m21.regs.get? .x10 = some (cell) := by
    simp (disch := decide) only [m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok21 : c.readable (cell) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value21 : loadWord p m21 (cell) = row.leave.departure.member := by
    exact fields.mesh.fields.member
  let m22 := advanceRegister c.base 21 m21 .x5 (row.leave.departure.member)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=cell) (a:=cell) (word:=row.leave.departure.member) e
    (.Regidx 10) (.Regidx 5) 0 .x5 id rfl ok21 (e.aligned _ ok21) (by change cell + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p21_10)) value21 put5 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (cell,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p21_10]; simp
  have p22_5 : m22.regs.get? .x5 = some (row.leave.departure.member) := by
    simp (disch := decide) only [m22,m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex22 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 22 m22) _ (.Regidx 5) (.Regidx 5) .ANDI (row.leave.departure.member) 2
    (reg5 _ _ ((prepare_read (by decide)).trans p22_5)) (put5 _ _)
  let m23 := advanceRegister c.base 22 m22 .x5 (row.leave.departure.member &&& 2#64)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x5 (row.leave.departure.member &&& 2#64) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have branch : m23.regs.get? .x5 = some (row.leave.departure.member &&& 2#64) := by
    simp (disch := decide) only [m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have run := (stepBranch (j:=29) (k:=24) e l23 24 (.Regidx 5) (.Regidx 0)
    .BEQ (row.leave.departure.member &&& 2#64) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BEQ (row.leave.departure.member &&& 2#64) 0#64 = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,test]
  rw [cond,if_neg (by decide : ¬false = true)] at run
  let m24 := proceed c.base 23 m23
  obtain ⟨edge,done⟩ := l23.fall (j:=24) e rfl run
  have r23 : Recorded c (event c.base 23) m23 m24 := edge.recorded rfl
  refine ⟨m24,(r21 (r22 (r23 (.done _)))),done,?_,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]

theorem reloaded (e : Boundary c p s)
    (l27 : Live c p s t 27) (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t cell topic count)
    : ∃ u, Segment c.base c.caller t (reload c) u ∧ Live c p s u 29 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = t.mem ∧ controls u = controls t ∧
      u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic := by
  let m27 := t
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok27 : c.readable (c.frame+32) 8 := (canRead (.inl (.inr (.inr (.inr (.inl rfl))))))
  have value27 : loadWord p m27 (c.frame+32) = cell := by
    exact slots.cellAt
  let m28 := advanceRegister c.base 27 m27 .x10 (cell)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+32) (word:=cell) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok27 (e.aligned _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) value27 put10 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+32,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p27_2]; rfl
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok28 : c.readable (c.frame+40) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have value28 : loadWord p m28 (c.frame+40) = topic := by
    exact slots.topicAt
  let m29 := advanceRegister c.base 28 m28 .x11 (topic)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+40) (word:=topic) e
    (.Regidx 2) (.Regidx 11) 40 .x11 id rfl ok28 (e.aligned _ ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) value28 put11 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+40,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p28_2]; rfl
  refine ⟨m29,(r27 (r28 (.done _))),l29,?_,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,sp]

end Libp2p.GossipPeerDown.RISCV64
