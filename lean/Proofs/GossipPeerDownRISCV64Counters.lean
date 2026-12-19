import Proofs.GossipPeerDownRISCV64Called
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

theorem counted (e : Boundary c p s)
    (l29 : Live c p s t 29) (sp : t.regs.get? .x2 = some c.frame)
    (cellAt : t.regs.get? .x10 = some cell) (topicAt : t.regs.get? .x11 = some topic)
    (occ : c.a.atRow cell topic row) (fields : BeforeClear (loadWord p t) cell topic row) :
    ∃ u, Segment c.base c.caller t (countEvents c cell topic ++ if released row then release c topic else []) u ∧
      Live c p s u 47 ∧ u.regs.get? .x2 = some c.frame ∧
      u.mem = (finishRow (storeWord p) cell topic row t).mem ∧ controls u = controls t ∧
      u.regs.get? .x10 = some cell ∧ u.regs.get? .x11 = some topic := by
  have d := (e.geometry.layout _ _ _ occ).toBuffers.topicApart
  have cf := (e.geometry.layout _ _ _ occ).toBuffers.cellFits
  have tf := (e.geometry.layout _ _ _ occ).toBuffers.topicFits
  have n8 : topic+8 ≠ cell := by bv_omega
  have n288 : topic+288 ≠ cell := by bv_omega
  let m29 := t
  have p29_10 : m29.regs.get? .x10 = some (cell) := by
    simp (disch := decide) only [m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok29 : c.readable (cell) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value29 : loadWord p m29 (cell) = member row := by
    exact fields.member
  let m30 := advanceRegister c.base 29 m29 .x5 (member row)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=cell) (a:=cell) (word:=member row) e
    (.Regidx 10) (.Regidx 5) 0 .x5 id rfl ok29 (e.aligned _ ok29) (by change cell + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p29_10)) value29 put5 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (cell,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p29_10]; simp
  have p30_5 : m30.regs.get? .x5 = some (member row) := by
    simp (disch := decide) only [m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 5) (.Regidx 6) .ANDI (member row) 1
    (reg5 _ _ ((prepare_read (by decide)).trans p30_5)) (put6 _ _)
  let m31 := advanceRegister c.base 30 m30 .x6 (member row &&& 1#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x6 (member row &&& 1#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have p31_11 : m31.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok31 : c.readable (topic+312) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value31 : loadWord p m31 (topic+312) = row.peers := by
    exact fields.peers
  let m32 := advanceRegister c.base 31 m31 .x7 (row.peers)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=topic) (a:=topic+312) (word:=row.peers) e
    (.Regidx 11) (.Regidx 7) 312 .x7 id rfl ok31 (e.aligned _ ok31) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p31_11)) value31 put7 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (topic+312,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x11).map fun a => (a+312#64,8)) = _
    rw [p31_11]; rfl
  have p32_7 : m32.regs.get? .x7 = some (row.peers) := by
    simp (disch := decide) only [m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p32_6 : m32.regs.get? .x6 = some (member row &&& 1#64) := by
    simp (disch := decide) only [m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex32 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 32 m32) _ (.Regidx 7) (.Regidx 6) (.Regidx 7) .SUB (row.peers) (member row &&& 1#64)
    (reg7 _ _ ((prepare_read (by decide)).trans p32_7)) (reg6 _ _ ((prepare_read (by decide)).trans p32_6)) (put7 _ _)
  let m33 := advanceRegister c.base 32 m32 .x7 (peers row)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x7 (peers row) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have p33_11 : m33.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p33_7 : m33.regs.get? .x7 = some (peers row) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok33 : c.writable (topic+312) := (.inr (Args.changing occ (by simp [rowWrite])))
  let m34 := storeAdvanced p c.base 33 m33 (topic+312) (peers row)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (ptr:=topic) (a:=topic+312) (word:=peers row) e
    (.Regidx 7) (.Regidx 11) 312 rfl ok33 (alignWrite e ok33) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p33_11)) (reg7 _ _ ((prepare_read (by decide)).trans p33_7)) rfl
  have r33 : Recorded c (event c.base 33 (some (topic+312,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x11).map fun a => (a+312#64,8)) = _
    rw [p33_11]; rfl
  have p34_5 : m34.regs.get? .x5 = some (member row) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex34 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 34 m34) _ (.Regidx 5) (.Regidx 5) .SRLI (member row) 2
    (reg5 _ _ ((prepare_read (by decide)).trans p34_5)) (put5 _ _)
  let m35 := advanceRegister c.base 34 m34 .x5 (member row >>> 2)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x5 (member row >>> 2) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have p35_5 : m35.regs.get? .x5 = some (member row >>> 2) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex35 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 35 m35) _ (.Regidx 5) (.Regidx 6) .ANDI (member row >>> 2) 1
    (reg5 _ _ ((prepare_read (by decide)).trans p35_5)) (put6 _ _)
  let m36 := advanceRegister c.base 35 m35 .x6 ((member row >>> 2) &&& 1#64)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x6 ((member row >>> 2) &&& 1#64) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have p36_11 : m36.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok36 : c.readable (topic+296) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value36 : loadWord p m36 (topic+296) = row.fanout := by
    change loadWord p (storeWord p m33 (topic+312) (peers row)) (topic+296) = _
    rw [loadStore e ok33 ok36]
    simp only [writeView,if_neg (show topic+296 ≠ topic+312 by bv_omega)]
    exact fields.fanout
  let m37 := advanceRegister c.base 36 m36 .x28 (row.fanout)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=topic) (a:=topic+296) (word:=row.fanout) e
    (.Regidx 11) (.Regidx 28) 296 .x28 id rfl ok36 (e.aligned _ ok36) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p36_11)) value36 put28 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (topic+296,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x11).map fun a => (a+296#64,8)) = _
    rw [p36_11]; rfl
  have p37_28 : m37.regs.get? .x28 = some (row.fanout) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p37_6 : m37.regs.get? .x6 = some ((member row >>> 2) &&& 1#64) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex37 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 37 m37) _ (.Regidx 28) (.Regidx 6) (.Regidx 28) .SUB (row.fanout) ((member row >>> 2) &&& 1#64)
    (reg28 _ _ ((prepare_read (by decide)).trans p37_28)) (reg6 _ _ ((prepare_read (by decide)).trans p37_6)) (put28 _ _)
  let m38 := advanceRegister c.base 37 m37 .x28 (fanout row)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x28 (fanout row) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have p38_11 : m38.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p38_28 : m38.regs.get? .x28 = some (fanout row) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok38 : c.writable (topic+296) := (.inr (Args.changing occ (by simp [rowWrite])))
  let m39 := storeAdvanced p c.base 38 m38 (topic+296) (fanout row)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (ptr:=topic) (a:=topic+296) (word:=fanout row) e
    (.Regidx 28) (.Regidx 11) 296 rfl ok38 (alignWrite e ok38) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p38_11)) (reg28 _ _ ((prepare_read (by decide)).trans p38_28)) rfl
  have r38 : Recorded c (event c.base 38 (some (topic+296,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x11).map fun a => (a+296#64,8)) = _
    rw [p38_11]; rfl
  have p39_10 : m39.regs.get? .x10 = some (cell) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok39 : c.writable (cell) := (.inr (Args.changing occ (by simp [rowWrite])))
  let m40 := storeAdvanced p c.base 39 m39 (cell) (0)
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (ptr:=cell) (a:=cell) (word:=0) e
    (.Regidx 0) (.Regidx 10) 0 rfl ok39 (alignWrite e ok39) (by change cell + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p39_10)) rfl rfl
  have r39 : Recorded c (event c.base 39 (some (cell,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p39_10]; simp
  have p40_11 : m40.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok40 : c.readable (topic+8) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value40 : loadWord p m40 (topic+8) = row.leave.departure.flags := by
    change loadWord p (storeWord p (storeWord p (storeWord p m33 (topic+312) (peers row)) (topic+296) (fanout row)) cell 0) (topic+8) = _
    simp only [loadStore e ok39 ok40 0,loadStore e ok38 ok40,loadStore e ok33 ok40,writeView,if_neg n8]
    simpa [show topic+8 ≠ topic+296 by bv_omega,show topic+8 ≠ topic+312 by bv_omega] using fields.flags
  let m41 := advanceRegister c.base 40 m40 .x5 (row.leave.departure.flags)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=topic) (a:=topic+8) (word:=row.leave.departure.flags) e
    (.Regidx 11) (.Regidx 5) 8 .x5 id rfl ok40 (e.aligned _ ok40) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p40_11)) value40 put5 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (topic+8,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p40_11]; rfl
  have p41_11 : m41.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok41 : c.readable (topic+288) 8 := ⟨rfl,.inr (.inl (Args.containsRow occ (by simp [rowWord,cellWord,topicWord])))⟩
  have value41 : loadWord p m41 (topic+288) = mesh row := by
    change loadWord p (storeWord p (storeWord p (storeWord p m33 (topic+312) (peers row)) (topic+296) (fanout row)) cell 0) (topic+288) = _
    simp only [loadStore e ok39 ok41 0,loadStore e ok38 ok41,loadStore e ok33 ok41,writeView,if_neg n288]
    simpa [show topic+288 ≠ topic+296 by bv_omega,show topic+288 ≠ topic+312 by bv_omega] using fields.mesh
  let m42 := advanceRegister c.base 41 m41 .x6 (mesh row)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=topic) (a:=topic+288) (word:=mesh row) e
    (.Regidx 11) (.Regidx 6) 288 .x6 id rfl ok41 (e.aligned _ ok41) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p41_11)) value41 put6 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (topic+288,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x11).map fun a => (a+288#64,8)) = _
    rw [p41_11]; rfl
  have p42_5 : m42.regs.get? .x5 = some (row.leave.departure.flags) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p42_7 : m42.regs.get? .x7 = some (peers row) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex42 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 42 m42) _ (.Regidx 5) (.Regidx 7) (.Regidx 5) .OR (row.leave.departure.flags) (peers row)
    (reg5 _ _ ((prepare_read (by decide)).trans p42_5)) (reg7 _ _ ((prepare_read (by decide)).trans p42_7)) (put5 _ _)
  let m43 := advanceRegister c.base 42 m42 .x5 (row.leave.departure.flags ||| peers row)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x5 (row.leave.departure.flags ||| peers row) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have p43_5 : m43.regs.get? .x5 = some (row.leave.departure.flags ||| peers row) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p43_6 : m43.regs.get? .x6 = some (mesh row) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex43 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 43 m43) _ (.Regidx 5) (.Regidx 6) (.Regidx 5) .OR (row.leave.departure.flags ||| peers row) (mesh row)
    (reg5 _ _ ((prepare_read (by decide)).trans p43_5)) (reg6 _ _ ((prepare_read (by decide)).trans p43_6)) (put5 _ _)
  let m44 := advanceRegister c.base 43 m43 .x5 (row.leave.departure.flags ||| peers row ||| mesh row)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x5 (row.leave.departure.flags ||| peers row ||| mesh row) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have p44_5 : m44.regs.get? .x5 = some (row.leave.departure.flags ||| peers row ||| mesh row) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p44_28 : m44.regs.get? .x28 = some (fanout row) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex44 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 44 m44) _ (.Regidx 5) (.Regidx 28) (.Regidx 5) .OR (row.leave.departure.flags ||| peers row ||| mesh row) (fanout row)
    (reg5 _ _ ((prepare_read (by decide)).trans p44_5)) (reg28 _ _ ((prepare_read (by decide)).trans p44_28)) (put5 _ _)
  let m45 := advanceRegister c.base 44 m44 .x5 (row.leave.departure.flags ||| peers row ||| mesh row ||| fanout row)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x5 (row.leave.departure.flags ||| peers row ||| mesh row ||| fanout row) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have branch : m45.regs.get? .x5 = some (row.leave.departure.flags ||| peers row ||| mesh row ||| fanout row) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have run := (stepBranch (j:=47) (k:=46) e l45 8 (.Regidx 5) (.Regidx 0)
    .BNE (row.leave.departure.flags ||| peers row ||| mesh row ||| fanout row) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch)) rfl).1
  have iff := TopicTidy.gate row.leave.departure.flags (peers row) (mesh row) (fanout row)
  by_cases rel : released row
  · have cond : BehaviourPenalty.RISCV64.branchTaken .BNE (row.leave.departure.flags ||| peers row ||| mesh row ||| fanout row) 0#64 = false := by
      simp only [BehaviourPenalty.RISCV64.branchTaken,iff.mpr rel]; simp
    rw [cond,if_neg (by decide : ¬false = true)] at run
    let m46 := proceed c.base 45 m45
    obtain ⟨edge,l46⟩ := l45.fall (j:=46) e rfl run
    have r45 : Recorded c (event c.base 45) m45 m46 := edge.recorded rfl
    have p46_11 : m46.regs.get? .x11 = some (topic) := by
      simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
    have ok46 : c.writable (topic) := (.inr (Args.changing occ (by simp [rowWrite])))
    let m47 := storeAdvanced p c.base 46 m46 (topic) (0)
    obtain ⟨h46,l47⟩ := l46.store (j:=47) (ptr:=topic) (a:=topic) (word:=0) e
      (.Regidx 0) (.Regidx 11) 0 rfl ok46 (alignWrite e ok46) (by change topic + 0#64 = _; simp)
      (reg11 _ _ ((prepare_read (by decide)).trans p46_11)) rfl rfl
    have r46 : Recorded c (event c.base 46 (some (topic,8))) m46 m47 := by
      apply h46.recorded
      change event c.base 46 ((m46.regs.get? .x11).map fun a => (a+0#64,8)) = _
      rw [p46_11]; simp
    simp only [finishRow,if_pos rel]
    refine ⟨m47,(r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (.done _))))))))))))))))))),l47,?_,rfl,?_,?_,?_⟩
    all_goals simp (disch := decide) only [controls,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  · have ne := mt iff.mp rel
    have cond : BehaviourPenalty.RISCV64.branchTaken .BNE (row.leave.departure.flags ||| peers row ||| mesh row ||| fanout row) 0#64 = true := by
      simp [BehaviourPenalty.RISCV64.branchTaken,ne,-BitVec.or_eq_zero_iff]
    rw [cond,if_pos rfl] at run
    let m47 := redirect c.base 45 47 m45
    obtain ⟨edge,l47⟩ := l45.taken (j:=47) e run
    have r45 : Recorded c (event c.base 45) m45 m47 := edge.recorded rfl
    simp only [finishRow,if_neg rel,List.append_nil]
    refine ⟨m47,(r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (.done _)))))))))))))))))),l47,?_,rfl,?_,?_,?_⟩
    all_goals simp (disch := decide) only [controls,m47,m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]

end Libp2p.GossipPeerDown.RISCV64
