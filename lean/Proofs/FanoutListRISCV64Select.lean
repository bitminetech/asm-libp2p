import Proofs.FanoutListRISCV64Invoke
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure Selected (c : Call) (p : Mapping) (s t : Machine) : Prop extends At c p s t (c.base+140) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  topic : t.regs.get? .x14 = some c.a.topic
  limit : t.regs.get? .x15 = some (word (FanoutList.limit c.a.q))
  drawn : Drawn c.a (view p t)

theorem carry (a b : Word) :
    BehaviourPenalty.RISCV64.branchTaken .BGEU a b = decide (b.toNat ≤ a.toNat) := by
  simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt]

theorem selectLimit (e : Boundary c p s) (h : At c p s t (c.base+104))
    (data : Drawn c.a (view p t)) (len : (view p t).read64 (c.rangePtr+8) = word (pool c.a.q).length) :
    ∃ u, Segment c.base c.caller t (compareEvents c ++ (if (pool c.a.q).length < c.a.q.degree then lowerEvents c else [])) u ∧ Selected c p s u := by
  have fits : (word (pool c.a.q).length).toNat = (pool c.a.q).length := by
    have := pool_bound c.a.q
    have := e.geometry.count
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have degreeFit : (word c.a.q.degree).toNat = c.a.q.degree := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.geometry.degree]
  let m26 := t
  have l26 : Live c p s m26 26 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have size : (view p t).read64 (c.frame+72) = word (pool c.a.q).length := by
    simpa [Call.rangePtr,BitVec.add_assoc] using len
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok26 : c.access (c.frame) 8 := (.inl ⟨rfl,.inl (.inl rfl)⟩)
  have value26 : loadWord p m26 (c.frame) = c.a.peers := by
    rw [readView]; exact h.saved.peers
  let m27 := advanceRegister c.base 26 m26 .x10 (c.a.peers)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame) (word:=c.a.peers) e
    (.Regidx 2) (.Regidx 10) 0 .x10 id rfl ok26 (e.readAligned _ _ ok26) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) value26 put10 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p26_2]; simp
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok27 : c.access (c.frame+8) 8 := (.inl ⟨rfl,.inl (.inr (.inl rfl))⟩)
  have value27 : loadWord p m27 (c.frame+8) = c.a.column := by
    rw [readView]; exact h.saved.column
  let m28 := advanceRegister c.base 27 m27 .x11 (c.a.column)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+8) (word:=c.a.column) e
    (.Regidx 2) (.Regidx 11) 8 .x11 id rfl ok27 (e.readAligned _ _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) value27 put11 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+8,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p27_2]; rfl
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok28 : c.access (c.frame+16) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
  have value28 : loadWord p m28 (c.frame+16) = c.a.transfer := by
    rw [readView]; exact h.saved.transfer
  let m29 := advanceRegister c.base 28 m28 .x12 (c.a.transfer)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.transfer) e
    (.Regidx 2) (.Regidx 12) 16 .x12 id rfl ok28 (e.readAligned _ _ ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) value28 put12 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+16,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p28_2]; rfl
  have p29_2 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok29 : c.access (c.frame+24) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩)
  have value29 : loadWord p m29 (c.frame+24) = c.a.list := by
    rw [readView]; exact h.saved.list
  let m30 := advanceRegister c.base 29 m29 .x13 (c.a.list)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.list) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok29 (e.readAligned _ _ ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p29_2)) value29 put13 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+24,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p29_2]; rfl
  have p30_2 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok30 : c.access (c.frame+32) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value30 : loadWord p m30 (c.frame+32) = c.a.topic := by
    rw [readView]; exact h.saved.topic
  let m31 := advanceRegister c.base 30 m30 .x14 (c.a.topic)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.topic) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok30 (e.readAligned _ _ ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p30_2)) value30 put14 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+32,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p30_2]; rfl
  have p31_2 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok31 : c.access (c.frame+56) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
  have value31 : loadWord p m31 (c.frame+56) = word c.a.q.degree := by
    rw [readView]; exact h.saved.degree
  let m32 := advanceRegister c.base 31 m31 .x15 (word c.a.q.degree)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.frame) (a:=c.frame+56) (word:=word c.a.q.degree) e
    (.Regidx 2) (.Regidx 15) 56 .x15 id rfl ok31 (e.readAligned _ _ ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p31_2)) value31 put15 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+56,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p31_2]; rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok32 : c.access (c.frame+72) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))⟩)
  have value32 : loadWord p m32 (c.frame+72) = word (pool c.a.q).length := by
    rw [readView]; exact size
  let m33 := advanceRegister c.base 32 m32 .x5 (word (pool c.a.q).length)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.frame) (a:=c.frame+72) (word:=word (pool c.a.q).length) e
    (.Regidx 2) (.Regidx 5) 72 .x5 id rfl ok32 (e.readAligned _ _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) value32 put5 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+72,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p32_2]; rfl
  have lhs : m33.regs.get? .x5 = some (word (pool c.a.q).length) := advance_known _ _ _ _ _ (by decide)
  have rhs : m33.regs.get? .x15 = some (word c.a.q.degree) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have run := (stepBranch (j:=35) (k:=34) e l33 8 (.Regidx 5) (.Regidx 15)
    .BGEU (word (pool c.a.q).length) (word c.a.q.degree) rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans lhs)) (reg15 _ _ ((prepare_read (by decide)).trans rhs))).1
  rw [carry,fits,degreeFit] at run
  by_cases lt : (pool c.a.q).length < c.a.q.degree
  · rw [if_pos lt]
    rw [if_neg (by simp [Nat.not_le.mpr lt])] at run
    obtain ⟨edge,l34⟩ := l33.fall (j:=34) e rfl run
    let m34 := proceed c.base 33 m33
    have r33 : Recorded c (event c.base 33) m33 m34 := edge.recorded rfl
    have p34_5 : m34.regs.get? .x5 = some (word (pool c.a.q).length) := by
      simp (disch := decide) only [m34,advance_known,advance_other,store_other,redirected,proceeded,proceeded,lhs]
    have ex34 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 34 m34) _ (.Regidx 5) (.Regidx 15) .ADDI (word (pool c.a.q).length) 0
      (reg5 _ _ ((prepare_read (by decide)).trans p34_5)) (put15 _ _)
    have same34 : BehaviourPenalty.RISCV64.immediateResult .ADDI (word (pool c.a.q).length) 0 = word (pool c.a.q).length := by
      change word (pool c.a.q).length + 0#64 = _
      simp
    rw [same34] at ex34
    let m35 := advanceRegister c.base 34 m34 .x15 (word (pool c.a.q).length)
    obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x15 (word (pool c.a.q).length) rfl (by decide) rfl ex34
    have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
    refine ⟨m35,(r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (.done _)))))))))),⟨⟨⟨l35.stable,h.frame,h.saved⟩,l35.pc,?_⟩,?_,?_,?_,?_,?_,?_,data⟩⟩
    all_goals simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id,limit,Nat.min_eq_left (Nat.le_of_lt lt)]
  · rw [if_neg lt]
    have ge := Nat.le_of_not_lt lt
    rw [if_pos (by simp [ge])] at run
    obtain ⟨edge,l35⟩ := l33.taken (j:=35) e run
    refine ⟨_,(r26 (r27 (r28 (r29 (r30 (r31 (r32 (edge.recorded (data:=none) rfl (.done _))))))))),⟨⟨⟨l35.stable,h.frame,h.saved⟩,l35.pc,?_⟩,?_,?_,?_,?_,?_,?_,data⟩⟩
    all_goals simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id,limit,Nat.min_eq_right ge]

end Libp2p.FanoutList.RISCV64
