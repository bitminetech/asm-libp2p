import Proofs.OnUnsubscribeRISCV64Jump
import Proofs.OnUnsubscribeRISCV64Position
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
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 put31)
variable {i j : Nat}

structure Pruning (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends Held c p s t where
  rack : Pending c (view p t) i j
  prior : beforeRow c p s i j (project c.a (view p t))
  site : PruneSite c t

structure PruneDone (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends At c p s t (c.base+264) where
  rack : Pending c (view p t) i j
  prior : afterPrune c p s i j (project c.a (view p t))

theorem invokePrune (e : Boundary c p s) (h : Joined c p s t i j) :
    ∃ u, Segment c.base c.caller t (pruneEvents c) u ∧ Pruning c p s u i j := by
  have item1 : c.localWord (c.frame+32) := (.inr (.inr (.inr (.inl rfl))))
  let a1 := (view p t).write64 (c.frame+32) (c.a.cell i j)
  have intact1 : Untouched c.a (view p t) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view p t) a1 := intact1
  have item2 : c.localWord (c.frame+48) := (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  let a2 := a1.write64 (c.frame+48) (word (c.a.q.peers - j))
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a (view p t) a2 := (intact1.trans intact2)
  have item3 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let a3 := a2.write64 (c.frame+80) (word j)
  have intact3 : Untouched c.a a2 a3 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item3 _ hx) hy)
  have data3 : Untouched c.a (view p t) a3 := ((intact1.trans intact2).trans intact3)
  have val63 : a3.read64 (c.frame+16) = c.a.state := by
    unfold a3 a2 a1
    rw [savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+48) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+32) (c.frame+16) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
    exact h.saved.state
  have saved : Slots c s a3 := by
    unfold a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+80) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+8) _ (.inr (.inr (.inr (.inl rfl)))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+16) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+80) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+112) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.now
  have rack : Pending c a3 i j := by
    unfold a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+80) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+24) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+80) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+88) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame+80) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+72) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+80) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+56) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+80) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+64) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame+80) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+40) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.stride
    · rw [savedWord e _ (c.frame+80) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+96) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.time
    · rw [savedWord e _ (c.frame+80) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+104) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.duration
    · rw [savedWord e _ (c.frame+80) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+80) (c.frame+48) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : beforeRow c p s i j (project c.a a3) := by
    rw [← data3.projectEq]
    exact h.prior
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p60_2 : m60.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m60,advance_known,advance_other,store_other,redirected,proceeded,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have p60_10 : m60.regs.get? .x10 = some (c.a.cell i j) := by
    simp (disch := decide) only [m60,advance_known,advance_other,store_other,redirected,proceeded,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have ok60 : c.writable (c.frame+32) := (.inl item1)
  let m61 := storeAdvanced p c.base 60 m60 (c.frame+32) (c.a.cell i j)
  obtain ⟨h60,l61⟩ := l60.store (j:=61) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cell i j) e
    (.Regidx 10) (.Regidx 2) 32 rfl ok60 (e.writeAligned _ ok60) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p60_2)) (reg10 _ _ ((prepare_read (by decide)).trans p60_10)) rfl
  have r60 : Recorded c (event c.base 60 (some (c.frame+32,8))) m60 m61 := by
    apply h60.recorded
    change event c.base 60 ((m60.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p60_2]; rfl
  have frame1 : Same c p s m61 := store_frame (t:=m60) (b:=c.base) (i:=60) e h.frame ok60
  have eq1 : view p m61 = a1 := by
    exact (store_view e c.base 60 m60 (c.frame+32) (c.a.cell i j)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+32) (c.a.cell i j))
        (show view p m60 = (view p t) from rfl))
  have p61_2 : m61.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m61,advance_known,advance_other,store_other,redirected,proceeded,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have p61_15 : m61.regs.get? .x15 = some (word (c.a.q.peers - j)) := by
    simp (disch := decide) only [m61,advance_known,advance_other,store_other,redirected,proceeded,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have ok61 : c.writable (c.frame+48) := (.inl item2)
  let m62 := storeAdvanced p c.base 61 m61 (c.frame+48) (word (c.a.q.peers - j))
  obtain ⟨h61,l62⟩ := l61.store (j:=62) (ptr:=c.frame) (a:=c.frame+48) (word:=word (c.a.q.peers - j)) e
    (.Regidx 15) (.Regidx 2) 48 rfl ok61 (e.writeAligned _ ok61) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p61_2)) (reg15 _ _ ((prepare_read (by decide)).trans p61_15)) rfl
  have r61 : Recorded c (event c.base 61 (some (c.frame+48,8))) m61 m62 := by
    apply h61.recorded
    change event c.base 61 ((m61.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p61_2]; rfl
  have frame2 : Same c p s m62 := store_frame (t:=m61) (b:=c.base) (i:=61) e frame1 ok61
  have eq2 : view p m62 = a2 := by
    exact (store_view e c.base 61 m61 (c.frame+48) (word (c.a.q.peers - j))).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+48) (word (c.a.q.peers - j)))
        (show view p m61 = a1 from eq1))
  have p62_2 : m62.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m62,advance_known,advance_other,store_other,redirected,proceeded,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have p62_13 : m62.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m62,advance_known,advance_other,store_other,redirected,proceeded,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have ok62 : c.writable (c.frame+80) := (.inl item3)
  let m63 := storeAdvanced p c.base 62 m62 (c.frame+80) (word j)
  obtain ⟨h62,l63⟩ := l62.store (j:=63) (ptr:=c.frame) (a:=c.frame+80) (word:=word j) e
    (.Regidx 13) (.Regidx 2) 80 rfl ok62 (e.writeAligned _ ok62) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p62_2)) (reg13 _ _ ((prepare_read (by decide)).trans p62_13)) rfl
  have r62 : Recorded c (event c.base 62 (some (c.frame+80,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p62_2]; rfl
  have frame3 : Same c p s m63 := store_frame (t:=m62) (b:=c.base) (i:=62) e frame2 ok62
  have eq3 : view p m63 = a3 := by
    exact (store_view e c.base 62 m62 (c.frame+80) (word j)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+80) (word j))
        (show view p m62 = a2 from eq2))
  have p63_2 : m63.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m63,advance_known,advance_other,store_other,redirected,proceeded,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have ok63 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value63 : loadWord p m63 (c.frame+16) = c.a.state := by
    rw [readView,eq3];exact val63
  let m64 := advanceRegister c.base 63 m63 .x10 (c.a.state)
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok63 (e.readAligned _ _ ok63) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p63_2)) value63 put10 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.frame+16,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p63_2]; rfl
  have p64_2 : m64.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m64,advance_known,advance_other,store_other,redirected,proceeded,m64,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have ex64 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 64 m64) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 80
    (read_x2 _ _ ((prepare_read (by decide)).trans p64_2)) (put11 _ _)
  let m65 := advanceRegister c.base 64 m64 .x11 (c.frame+80)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x11 (c.frame+80) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  obtain ⟨call,stable⟩ := transferPrune e l65
  let u := enterPrune c.base m65
  have r65 : Recorded c (event c.base 65) m65 u := call.recorded rfl
  have site : PruneSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterPrune_other,m65,m64,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
    · unfold u enterPrune
      rw [read_put_other _ _ _ _ (by decide),read_put,linkPrune]
      rfl
    all_goals simp (disch := decide) only [u,enterPrune_other,m65,m64,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining,id]
  have eq : view p u = a3 := eq3
  refine ⟨u,?_,⟨⟨stable,frame3,by rw [eq];exact saved⟩,by rw [eq];exact rack,
    by rw [eq];exact prior,site⟩⟩
  exact (r60 (r61 (r62 (r63 (r64 (r65 (.done _)))))))

end Libp2p.OnUnsubscribe.RISCV64
