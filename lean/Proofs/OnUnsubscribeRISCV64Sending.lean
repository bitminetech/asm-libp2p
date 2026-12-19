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

structure Sending (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends Held c p s t where
  rack : Broadcast c (view p t) i
  prior : afterPeers c p s i (project c.a (view p t))
  site : AnnounceSite c t

structure AnnounceDone (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends At c p s t (c.base+388) where
  rack : Broadcast c (view p t) i
  prior : published c p s i (project c.a (view p t))

theorem invokeAnnounce (e : Boundary c p s) (h : Finished c p s t i) :
    ∃ u, Segment c.base c.caller t (sendEvents c) u ∧ Sending c p s u i := by
  have item1 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let a1 := (view p t).write64 (c.frame+80) (0#64)
  have intact1 : Untouched c.a (view p t) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view p t) a1 := intact1
  have item2 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let a2 := a1.write64 (c.frame+88) (0#64)
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a (view p t) a2 := (intact1.trans intact2)
  have item3 : c.localWord (c.frame+96) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  let a3 := a2.write64 (c.frame+96) (0#64)
  have intact3 : Untouched c.a a2 a3 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item3 _ hx) hy)
  have data3 : Untouched c.a (view p t) a3 := ((intact1.trans intact2).trans intact3)
  have val94 : a3.read64 (c.frame+16) = c.a.state := by
    unfold a3 a2 a1
    rw [savedWord e _ (c.frame+96) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
    exact h.saved.state
  have saved : Slots c s a3 := by
    unfold a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+96) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+96) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+96) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.now
  have rack : Broadcast c a3 i := by
    unfold a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+96) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+96) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+96) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+96) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+80) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame+96) (c.frame+80) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+88) (c.frame+80) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+96) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : afterPeers c p s i (project c.a a3) := by
    rw [← data3.projectEq]
    exact h.prior
  let m91 := t
  have l91 : Live c p s m91 91 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p91_2 : m91.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m91,advance_known,advance_other,store_other,redirected,proceeded,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok91 : c.writable (c.frame+80) := (.inl item1)
  let m92 := storeAdvanced p c.base 91 m91 (c.frame+80) (0#64)
  obtain ⟨h91,l92⟩ := l91.store (j:=92) (ptr:=c.frame) (a:=c.frame+80) (word:=0#64) e
    (.Regidx 0) (.Regidx 2) 80 rfl ok91 (e.writeAligned _ ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p91_2)) rfl rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+80,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p91_2]; rfl
  have frame1 : Same c p s m92 := store_frame (t:=m91) (b:=c.base) (i:=91) e h.frame ok91
  have eq1 : view p m92 = a1 := by
    exact (store_view e c.base 91 m91 (c.frame+80) (0#64)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+80) (0#64))
        (show view p m91 = (view p t) from rfl))
  have p92_2 : m92.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m92,advance_known,advance_other,store_other,redirected,proceeded,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok92 : c.writable (c.frame+88) := (.inl item2)
  let m93 := storeAdvanced p c.base 92 m92 (c.frame+88) (0#64)
  obtain ⟨h92,l93⟩ := l92.store (j:=93) (ptr:=c.frame) (a:=c.frame+88) (word:=0#64) e
    (.Regidx 0) (.Regidx 2) 88 rfl ok92 (e.writeAligned _ ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p92_2)) rfl rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+88,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p92_2]; rfl
  have frame2 : Same c p s m93 := store_frame (t:=m92) (b:=c.base) (i:=92) e frame1 ok92
  have eq2 : view p m93 = a2 := by
    exact (store_view e c.base 92 m92 (c.frame+88) (0#64)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+88) (0#64))
        (show view p m92 = a1 from eq1))
  have p93_2 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,advance_known,advance_other,store_other,redirected,proceeded,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok93 : c.writable (c.frame+96) := (.inl item3)
  let m94 := storeAdvanced p c.base 93 m93 (c.frame+96) (0#64)
  obtain ⟨h93,l94⟩ := l93.store (j:=94) (ptr:=c.frame) (a:=c.frame+96) (word:=0#64) e
    (.Regidx 0) (.Regidx 2) 96 rfl ok93 (e.writeAligned _ ok93) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p93_2)) rfl rfl
  have r93 : Recorded c (event c.base 93 (some (c.frame+96,8))) m93 m94 := by
    apply h93.recorded
    change event c.base 93 ((m93.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p93_2]; rfl
  have frame3 : Same c p s m94 := store_frame (t:=m93) (b:=c.base) (i:=93) e frame2 ok93
  have eq3 : view p m94 = a3 := by
    exact (store_view e c.base 93 m93 (c.frame+96) (0#64)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+96) (0#64))
        (show view p m93 = a2 from eq2))
  have p94_2 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,advance_known,advance_other,store_other,redirected,proceeded,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok94 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value94 : loadWord p m94 (c.frame+16) = c.a.state := by
    rw [readView,eq3];exact val94
  let m95 := advanceRegister c.base 94 m94 .x10 (c.a.state)
  obtain ⟨h94,l95⟩ := l94.load (j:=95) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok94 (e.readAligned _ _ ok94) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p94_2)) value94 put10 rfl (by decide) rfl
  have r94 : Recorded c (event c.base 94 (some (c.frame+16,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p94_2]; rfl
  have p95_2 : m95.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m95,advance_known,advance_other,store_other,redirected,proceeded,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex95 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 95 m95) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 56
    (read_x2 _ _ ((prepare_read (by decide)).trans p95_2)) (put11 _ _)
  let m96 := advanceRegister c.base 95 m95 .x11 (c.frame+56)
  obtain ⟨h95,l96⟩ := l95.writeReg (j:=96) e .x11 (c.frame+56) rfl (by decide) rfl ex95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  obtain ⟨call,stable⟩ := transferAnnounce e l96
  let u := enterAnnounce c.base m96
  have r96 : Recorded c (event c.base 96) m96 u := call.recorded rfl
  have site : AnnounceSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterAnnounce_other,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
    · unfold u enterAnnounce
      rw [read_put_other _ _ _ _ (by decide),read_put,linkAnnounce]
      rfl
    all_goals simp (disch := decide) only [u,enterAnnounce_other,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id]
  have eq : view p u = a3 := eq3
  refine ⟨u,?_,⟨⟨stable,frame3,by rw [eq];exact saved⟩,by rw [eq];exact rack,
    by rw [eq];exact prior,site⟩⟩
  exact (r91 (r92 (r93 (r94 (r95 (r96 (.done _)))))))

end Libp2p.OnUnsubscribe.RISCV64
