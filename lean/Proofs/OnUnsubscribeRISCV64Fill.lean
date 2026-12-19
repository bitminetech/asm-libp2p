import Models.OnUnsubscribeRISCV64Parts
import Proofs.OnUnsubscribeRISCV64Flag
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

structure Table (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers

structure Layout (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride

structure Ready (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride
  time : m.read64 (c.frame+96) = c.a.q.now
  duration : m.read64 (c.frame+104) = c.a.q.duration

structure Pending (c : Call) (m : Arm64.Memory) (i j : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride
  time : m.read64 (c.frame+96) = c.a.q.now
  duration : m.read64 (c.frame+104) = c.a.q.duration
  cellPos : m.read64 (c.frame+32) = c.a.cell i j
  remaining : m.read64 (c.frame+48) = word (c.a.q.peers - j)
  peer : m.read64 (c.frame+80) = word j

structure Broadcast (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  zero80 : m.read64 (c.frame+80) = 0#64
  zero88 : m.read64 (c.frame+88) = 0#64
  zero96 : m.read64 (c.frame+96) = 0#64

structure Filled (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends At  c p s t (c.base+172) where
  header : Header c.a (view p t)
  prior : begun c.a (view p s) i (project c.a (view p t))
  rack : Table c (view p t) i
  cell : t.regs.get? .x10 = some (word i)
  ptr : t.regs.get? .x14 = some (c.a.state)
  remaining : t.regs.get? .x15 = some (word c.a.q.peers)

theorem fill1 (e : Boundary c p s) (h : Flagged c p s t i) :
    ∃ u, Segment c.base c.caller t (tableEvents c) u ∧ Filled c p s u i := by
  have item1 : c.localWord (c.frame+24) := (.inr (.inr (.inl rfl)))
  let a1 := (view p t).write64 (c.frame+24) (c.a.topic i)
  have intact1 : Untouched c.a (view p t) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view p t) a1 := intact1
  have header1 := h.header.keep e.geometry data1
  have item2 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let a2 := a1.write64 (c.frame+88) (word i)
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a (view p t) a2 := (intact1.trans intact2)
  have header2 := h.header.keep e.geometry data2
  have val36 : a2.read64 (c.frame+16) = c.a.state := by
    unfold a2 a1
    rw [savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
        savedWord e _ (c.frame+24) (c.frame+16) _ (.inr (.inr (.inl rfl))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
    exact h.saved.state
  have item3 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let a3 := a2.write64 (c.frame+72) (c.a.topic i - c.a.state)
  have intact3 : Untouched c.a a2 a3 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item3 _ hx) hy)
  have data3 : Untouched c.a (view p t) a3 := ((intact1.trans intact2).trans intact3)
  have header3 := h.header.keep e.geometry data3
  have val39 := header3.start
  have item4 : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let a4 := a3.write64 (c.frame+56) (word c.a.peerStart)
  have intact4 : Untouched c.a a3 a4 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item4 _ hx) hy)
  have data4 : Untouched c.a (view p t) a4 := (((intact1.trans intact2).trans intact3).trans intact4)
  have header4 := h.header.keep e.geometry data4
  have val41 := header4.peers
  have item5 : c.localWord (c.frame+64) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let a5 := a4.write64 (c.frame+64) (word c.a.q.peers)
  have intact5 : Untouched c.a a4 a5 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item5 _ hx) hy)
  have data5 : Untouched c.a (view p t) a5 := ((((intact1.trans intact2).trans intact3).trans intact4).trans intact5)
  have header5 := h.header.keep e.geometry data5
  have saved : Slots c s a5 := by
    unfold a5 a4 a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+64) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+8) _ (.inr (.inr (.inl rfl))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+64) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+16) _ (.inr (.inr (.inl rfl))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+64) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+112) _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Table c a5 i := by
    unfold a5 a4 a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+64) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : begun c.a (view p s) i (project c.a a5) := by
    rw [← data5.projectEq]
    exact h.prior
  let m34 := t
  have l34 : Live c p s m34 34 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,advance_known,advance_other,store_other,redirected,proceeded,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have p34_11 : m34.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m34,advance_known,advance_other,store_other,redirected,proceeded,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok34 : c.writable (c.frame+24) := (.inl item1)
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+24) (c.a.topic i)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.topic i) e
    (.Regidx 11) (.Regidx 2) 24 rfl ok34 (e.writeAligned _ ok34) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) (reg11 _ _ ((prepare_read (by decide)).trans p34_11)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+24,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p34_2]; rfl
  have frame1 : Same c p s m35 := store_frame (t:=m34) (b:=c.base) (i:=34) e h.frame ok34
  have eq1 : view p m35 = a1 := by
    exact (store_view e c.base 34 m34 (c.frame+24) (c.a.topic i)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+24) (c.a.topic i))
        (show view p m34 = (view p t) from rfl))
  have p35_2 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,advance_known,advance_other,store_other,redirected,proceeded,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have p35_10 : m35.regs.get? .x10 = some (word i) := by
    simp (disch := decide) only [m35,advance_known,advance_other,store_other,redirected,proceeded,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok35 : c.writable (c.frame+88) := (.inl item2)
  let m36 := storeAdvanced p c.base 35 m35 (c.frame+88) (word i)
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (ptr:=c.frame) (a:=c.frame+88) (word:=word i) e
    (.Regidx 10) (.Regidx 2) 88 rfl ok35 (e.writeAligned _ ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p35_2)) (reg10 _ _ ((prepare_read (by decide)).trans p35_10)) rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+88,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p35_2]; rfl
  have frame2 : Same c p s m36 := store_frame (t:=m35) (b:=c.base) (i:=35) e frame1 ok35
  have eq2 : view p m36 = a2 := by
    exact (store_view e c.base 35 m35 (c.frame+88) (word i)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+88) (word i))
        (show view p m35 = a1 from eq1))
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,advance_known,advance_other,store_other,redirected,proceeded,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok36 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value36 : loadWord p m36 (c.frame+16) = c.a.state := by
    rw [readView,eq2];exact val36
  let m37 := advanceRegister c.base 36 m36 .x14 (c.a.state)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 14) 16 .x14 id rfl ok36 (e.readAligned _ _ ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) value36 put14 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+16,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p36_2]; rfl
  have p37_11 : m37.regs.get? .x11 = some (c.a.topic i) := by
    simp (disch := decide) only [m37,advance_known,advance_other,store_other,redirected,proceeded,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have p37_14 : m37.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m37,advance_known,advance_other,store_other,redirected,proceeded,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ex37 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 37 m37) _ (.Regidx 11) (.Regidx 14) (.Regidx 15) .SUB (c.a.topic i) (c.a.state)
    (reg11 _ _ ((prepare_read (by decide)).trans p37_11)) (reg14 _ _ ((prepare_read (by decide)).trans p37_14)) (put15 _ _)
  let m38 := advanceRegister c.base 37 m37 .x15 (c.a.topic i - c.a.state)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x15 (c.a.topic i - c.a.state) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have p38_2 : m38.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m38,advance_known,advance_other,store_other,redirected,proceeded,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have p38_15 : m38.regs.get? .x15 = some (c.a.topic i - c.a.state) := by
    simp (disch := decide) only [m38,advance_known,advance_other,store_other,redirected,proceeded,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok38 : c.writable (c.frame+72) := (.inl item3)
  let m39 := storeAdvanced p c.base 38 m38 (c.frame+72) (c.a.topic i - c.a.state)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (ptr:=c.frame) (a:=c.frame+72) (word:=c.a.topic i - c.a.state) e
    (.Regidx 15) (.Regidx 2) 72 rfl ok38 (e.writeAligned _ ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p38_2)) (reg15 _ _ ((prepare_read (by decide)).trans p38_15)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+72,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p38_2]; rfl
  have frame3 : Same c p s m39 := store_frame (t:=m38) (b:=c.base) (i:=38) e frame2 ok38
  have eq3 : view p m39 = a3 := by
    exact (store_view e c.base 38 m38 (c.frame+72) (c.a.topic i - c.a.state)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+72) (c.a.topic i - c.a.state))
        (show view p m38 = a2 from eq2))
  have p39_14 : m39.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m39,advance_known,advance_other,store_other,redirected,proceeded,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok39 : c.access (c.a.state+1328) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
  have value39 : loadWord p m39 (c.a.state+1328) = word c.a.peerStart := by
    rw [readView,eq3];exact val39
  let m40 := advanceRegister c.base 39 m39 .x15 (word c.a.peerStart)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=c.a.state) (a:=c.a.state+1328) (word:=word c.a.peerStart) e
    (.Regidx 14) (.Regidx 15) 1328 .x15 id rfl ok39 (e.readAligned _ _ ok39) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p39_14)) value39 put15 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.a.state+1328,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x14).map fun a => (a+1328#64,8)) = _
    rw [p39_14]; rfl
  have p40_2 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,advance_known,advance_other,store_other,redirected,proceeded,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have p40_15 : m40.regs.get? .x15 = some (word c.a.peerStart) := by
    simp (disch := decide) only [m40,advance_known,advance_other,store_other,redirected,proceeded,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok40 : c.writable (c.frame+56) := (.inl item4)
  let m41 := storeAdvanced p c.base 40 m40 (c.frame+56) (word c.a.peerStart)
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (ptr:=c.frame) (a:=c.frame+56) (word:=word c.a.peerStart) e
    (.Regidx 15) (.Regidx 2) 56 rfl ok40 (e.writeAligned _ ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p40_2)) (reg15 _ _ ((prepare_read (by decide)).trans p40_15)) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+56,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p40_2]; rfl
  have frame4 : Same c p s m41 := store_frame (t:=m40) (b:=c.base) (i:=40) e frame3 ok40
  have eq4 : view p m41 = a4 := by
    exact (store_view e c.base 40 m40 (c.frame+56) (word c.a.peerStart)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+56) (word c.a.peerStart))
        (show view p m40 = a3 from eq3))
  have p41_14 : m41.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m41,advance_known,advance_other,store_other,redirected,proceeded,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok41 : c.access (c.a.state+1336) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
  have value41 : loadWord p m41 (c.a.state+1336) = word c.a.q.peers := by
    rw [readView,eq4];exact val41
  let m42 := advanceRegister c.base 41 m41 .x15 (word c.a.q.peers)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=c.a.state) (a:=c.a.state+1336) (word:=word c.a.q.peers) e
    (.Regidx 14) (.Regidx 15) 1336 .x15 id rfl ok41 (e.readAligned _ _ ok41) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p41_14)) value41 put15 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (c.a.state+1336,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x14).map fun a => (a+1336#64,8)) = _
    rw [p41_14]; rfl
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,advance_known,advance_other,store_other,redirected,proceeded,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have p42_15 : m42.regs.get? .x15 = some (word c.a.q.peers) := by
    simp (disch := decide) only [m42,advance_known,advance_other,store_other,redirected,proceeded,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic]
  have ok42 : c.writable (c.frame+64) := (.inl item5)
  let m43 := storeAdvanced p c.base 42 m42 (c.frame+64) (word c.a.q.peers)
  obtain ⟨h42,l43⟩ := l42.store (j:=43) (ptr:=c.frame) (a:=c.frame+64) (word:=word c.a.q.peers) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok42 (e.writeAligned _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) (reg15 _ _ ((prepare_read (by decide)).trans p42_15)) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+64,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p42_2]; rfl
  have frame5 : Same c p s m43 := store_frame (t:=m42) (b:=c.base) (i:=42) e frame4 ok42
  have eq5 : view p m43 = a5 := by
    exact (store_view e c.base 42 m42 (c.frame+64) (word c.a.q.peers)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+64) (word c.a.q.peers))
        (show view p m42 = a4 from eq4))
  refine ⟨m43,(r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (.done _)))))))))),⟨⟨⟨l43.stable,frame5,by rw [show view p m43 = a5 from eq5];exact saved⟩,
    l43.pc,?_⟩,by rw [show view p m43 = a5 from eq5];exact header5,
    by rw [show view p m43 = a5 from eq5];exact prior,by rw [show view p m43 = a5 from eq5];exact rack,
    ?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.topic,id]

end Libp2p.OnUnsubscribe.RISCV64
