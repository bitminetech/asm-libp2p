import Proofs.OnUnsubscribeRISCV64Column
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

structure Limits (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends At  c p s t (c.base+224) where
  header : Header c.a (view p t)
  prior : begun c.a (view p s) i (project c.a (view p t))
  rack : Ready c (view p t) i
  cell : t.regs.get? .x10 = some (c.a.cell i 0)
  index : t.regs.get? .x13 = some (0#64)
  remaining : t.regs.get? .x15 = some (word c.a.q.peers)

theorem fill3 (e : Boundary c p s) (h : Column c p s t i) :
    ∃ u, Segment c.base c.caller t (limitsEvents c) u ∧ Limits c p s u i := by
  have val50 : (view p t).read64 (c.frame+112) = c.a.now := by
    skip
    exact h.saved.now
  have val51 := h.header.now
  have item1 : c.localWord (c.frame+96) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  let a1 := (view p t).write64 (c.frame+96) (c.a.q.now)
  have intact1 : Untouched c.a (view p t) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view p t) a1 := intact1
  have header1 := h.header.keep e.geometry data1
  have val53 := header1.duration
  have item2 : c.localWord (c.frame+104) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))
  let a2 := a1.write64 (c.frame+104) (c.a.q.duration)
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a (view p t) a2 := (intact1.trans intact2)
  have header2 := h.header.keep e.geometry data2
  have saved : Slots c s a2 := by
    unfold a2 a1
    refine ⟨?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+104) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+104) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+104) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Ready c a2 i := by
    unfold a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+104) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+104) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame+104) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+104) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+104) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame+104) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.stride
    · rw [savedWord e _ (c.frame+104) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : begun c.a (view p s) i (project c.a a2) := by
    rw [← data2.projectEq]
    exact h.prior
  let m50 := t
  have l50 : Live c p s m50 50 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p50_2 : m50.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m50,advance_known,advance_other,store_other,redirected,proceeded,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok50 : c.access (c.frame+112) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))⟩)
  have value50 : loadWord p m50 (c.frame+112) = c.a.now := by
    rw [readView];exact val50
  let m51 := advanceRegister c.base 50 m50 .x12 (c.a.now)
  obtain ⟨h50,l51⟩ := l50.load (j:=51) (ptr:=c.frame) (a:=c.frame+112) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 12) 112 .x12 id rfl ok50 (e.readAligned _ _ ok50) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p50_2)) value50 put12 rfl (by decide) rfl
  have r50 : Recorded c (event c.base 50 (some (c.frame+112,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p50_2]; rfl
  have p51_12 : m51.regs.get? .x12 = some (c.a.now) := by
    simp (disch := decide) only [m51,advance_known,advance_other,store_other,redirected,proceeded,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok51 : c.access (c.a.now) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))⟩)
  have value51 : loadWord p m51 (c.a.now) = c.a.q.now := by
    rw [readView];exact val51
  let m52 := advanceRegister c.base 51 m51 .x16 (c.a.q.now)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.a.now) (a:=c.a.now) (word:=c.a.q.now) e
    (.Regidx 12) (.Regidx 16) 0 .x16 id rfl ok51 (e.readAligned _ _ ok51) (by change c.a.now + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p51_12)) value51 put16 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.a.now,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p51_12]; simp
  have p52_2 : m52.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m52,advance_known,advance_other,store_other,redirected,proceeded,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have p52_16 : m52.regs.get? .x16 = some (c.a.q.now) := by
    simp (disch := decide) only [m52,advance_known,advance_other,store_other,redirected,proceeded,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok52 : c.writable (c.frame+96) := (.inl item1)
  let m53 := storeAdvanced p c.base 52 m52 (c.frame+96) (c.a.q.now)
  obtain ⟨h52,l53⟩ := l52.store (j:=53) (ptr:=c.frame) (a:=c.frame+96) (word:=c.a.q.now) e
    (.Regidx 16) (.Regidx 2) 96 rfl ok52 (e.writeAligned _ ok52) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p52_2)) (reg16 _ _ ((prepare_read (by decide)).trans p52_16)) rfl
  have r52 : Recorded c (event c.base 52 (some (c.frame+96,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p52_2]; rfl
  have frame1 : Same c p s m53 := store_frame (t:=m52) (b:=c.base) (i:=52) e h.frame ok52
  have eq1 : view p m53 = a1 := by
    exact (store_view e c.base 52 m52 (c.frame+96) (c.a.q.now)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+96) (c.a.q.now))
        (show view p m52 = (view p t) from rfl))
  have p53_14 : m53.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m53,advance_known,advance_other,store_other,redirected,proceeded,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok53 : c.access (c.a.state+840) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))⟩)
  have value53 : loadWord p m53 (c.a.state+840) = c.a.q.duration := by
    rw [readView,eq1];exact val53
  let m54 := advanceRegister c.base 53 m53 .x16 (c.a.q.duration)
  obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=c.a.state) (a:=c.a.state+840) (word:=c.a.q.duration) e
    (.Regidx 14) (.Regidx 16) 840 .x16 id rfl ok53 (e.readAligned _ _ ok53) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p53_14)) value53 put16 rfl (by decide) rfl
  have r53 : Recorded c (event c.base 53 (some (c.a.state+840,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x14).map fun a => (a+840#64,8)) = _
    rw [p53_14]; rfl
  have p54_2 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have p54_16 : m54.regs.get? .x16 = some (c.a.q.duration) := by
    simp (disch := decide) only [m54,advance_known,advance_other,store_other,redirected,proceeded,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok54 : c.writable (c.frame+104) := (.inl item2)
  let m55 := storeAdvanced p c.base 54 m54 (c.frame+104) (c.a.q.duration)
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (ptr:=c.frame) (a:=c.frame+104) (word:=c.a.q.duration) e
    (.Regidx 16) (.Regidx 2) 104 rfl ok54 (e.writeAligned _ ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p54_2)) (reg16 _ _ ((prepare_read (by decide)).trans p54_16)) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+104,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p54_2]; rfl
  have frame2 : Same c p s m55 := store_frame (t:=m54) (b:=c.base) (i:=54) e frame1 ok54
  have eq2 : view p m55 = a2 := by
    exact (store_view e c.base 54 m54 (c.frame+104) (c.a.q.duration)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+104) (c.a.q.duration))
        (show view p m54 = a1 from eq1))
  have ex55 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 55 m55) _ (.Regidx 0) (.Regidx 13) .ADDI (0#64) 0
    rfl (put13 _ _)
  have same55 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same55] at ex55
  let m56 := advanceRegister c.base 55 m55 .x13 (0#64)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x13 (0#64) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  refine ⟨m56,(r50 (r51 (r52 (r53 (r54 (r55 (.done _))))))),⟨⟨⟨l56.stable,frame2,by rw [show view p m56 = a2 from eq2];exact saved⟩,
    l56.pc,?_⟩,by rw [show view p m56 = a2 from eq2];exact header2,
    by rw [show view p m56 = a2 from eq2];exact prior,by rw [show view p m56 = a2 from eq2];exact rack,
    ?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining,id]

end Libp2p.OnUnsubscribe.RISCV64
