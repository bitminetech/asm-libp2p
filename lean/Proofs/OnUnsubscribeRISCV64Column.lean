import Proofs.OnUnsubscribeRISCV64Fill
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

structure Column (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends At  c p s t (c.base+200) where
  header : Header c.a (view p t)
  prior : begun c.a (view p s) i (project c.a (view p t))
  rack : Layout c (view p t) i
  cell : t.regs.get? .x10 = some (c.a.cell i 0)
  ptr : t.regs.get? .x14 = some (c.a.state)
  remaining : t.regs.get? .x15 = some (word c.a.q.peers)

theorem fill2 (e : Boundary c p s) (h : Filled c p s t i) :
    ∃ u, Segment c.base c.caller t (columnEvents c) u ∧ Column c p s u i := by
  have val43 := h.header.count
  have item1 : c.localWord (c.frame+40) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let a1 := (view p t).write64 (c.frame+40) (c.a.stride)
  have intact1 : Untouched c.a (view p t) a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a (view p t) a1 := intact1
  have header1 := h.header.keep e.geometry data1
  have val46 := header1.matrix
  have saved : Slots c s a1 := by
    unfold a1
    refine ⟨?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+40) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+40) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+40) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Layout c a1 i := by
    unfold a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+40) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+40) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame+40) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+40) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+40) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.total
    · rw [savedHere]
  have prior : begun c.a (view p s) i (project c.a a1) := by
    rw [← data1.projectEq]
    exact h.prior
  let m43 := t
  have l43 : Live c p s m43 43 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p43_14 : m43.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,redirected,proceeded,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok43 : c.access (c.a.state+1352) 8 := (.inl ⟨rfl,(.inr (.inr (.inl rfl)))⟩)
  have value43 : loadWord p m43 (c.a.state+1352) = word c.a.q.count := by
    rw [readView];exact val43
  let m44 := advanceRegister c.base 43 m43 .x16 (word c.a.q.count)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.a.state) (a:=c.a.state+1352) (word:=word c.a.q.count) e
    (.Regidx 14) (.Regidx 16) 1352 .x16 id rfl ok43 (e.readAligned _ _ ok43) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p43_14)) value43 put16 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.a.state+1352,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x14).map fun a => (a+1352#64,8)) = _
    rw [p43_14]; rfl
  have p44_16 : m44.regs.get? .x16 = some (word c.a.q.count) := by
    simp (disch := decide) only [m44,advance_known,advance_other,store_other,redirected,proceeded,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ex44 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 44 m44) _ (.Regidx 16) (.Regidx 16) .SLLI (word c.a.q.count) 6
    (reg16 _ _ ((prepare_read (by decide)).trans p44_16)) (put16 _ _)
  let m45 := advanceRegister c.base 44 m44 .x16 (c.a.stride)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x16 (c.a.stride) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have p45_2 : m45.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m45,advance_known,advance_other,store_other,redirected,proceeded,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have p45_16 : m45.regs.get? .x16 = some (c.a.stride) := by
    simp (disch := decide) only [m45,advance_known,advance_other,store_other,redirected,proceeded,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok45 : c.writable (c.frame+40) := (.inl item1)
  let m46 := storeAdvanced p c.base 45 m45 (c.frame+40) (c.a.stride)
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.stride) e
    (.Regidx 16) (.Regidx 2) 40 rfl ok45 (e.writeAligned _ ok45) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p45_2)) (reg16 _ _ ((prepare_read (by decide)).trans p45_16)) rfl
  have r45 : Recorded c (event c.base 45 (some (c.frame+40,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p45_2]; rfl
  have frame1 : Same c p s m46 := store_frame (t:=m45) (b:=c.base) (i:=45) e h.frame ok45
  have eq1 : view p m46 = a1 := by
    exact (store_view e c.base 45 m45 (c.frame+40) (c.a.stride)).trans
      (congrArg (fun a : Arm64.Memory => a.write64 (c.frame+40) (c.a.stride))
        (show view p m45 = (view p t) from rfl))
  have p46_14 : m46.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m46,advance_known,advance_other,store_other,redirected,proceeded,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ok46 : c.access (c.a.state+1360) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩)
  have value46 : loadWord p m46 (c.a.state+1360) = word c.a.matrix := by
    rw [readView,eq1];exact val46
  let m47 := advanceRegister c.base 46 m46 .x16 (word c.a.matrix)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=c.a.state) (a:=c.a.state+1360) (word:=word c.a.matrix) e
    (.Regidx 14) (.Regidx 16) 1360 .x16 id rfl ok46 (e.readAligned _ _ ok46) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p46_14)) value46 put16 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.a.state+1360,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x14).map fun a => (a+1360#64,8)) = _
    rw [p46_14]; rfl
  have p47_14 : m47.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have p47_16 : m47.regs.get? .x16 = some (word c.a.matrix) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ex47 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 47 m47) _ (.Regidx 14) (.Regidx 16) (.Regidx 16) .ADD (c.a.state) (word c.a.matrix)
    (reg14 _ _ ((prepare_read (by decide)).trans p47_14)) (reg16 _ _ ((prepare_read (by decide)).trans p47_16)) (put16 _ _)
  let m48 := advanceRegister c.base 47 m47 .x16 (c.a.state+word c.a.matrix)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x16 (c.a.state+word c.a.matrix) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have p48_10 : m48.regs.get? .x10 = some (word i) := by
    simp (disch := decide) only [m48,advance_known,advance_other,store_other,redirected,proceeded,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ex48 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 48 m48) _ (.Regidx 10) (.Regidx 10) .SLLI (word i) 6
    (reg10 _ _ ((prepare_read (by decide)).trans p48_10)) (put10 _ _)
  let m49 := advanceRegister c.base 48 m48 .x10 (word i <<< 6)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x10 (word i <<< 6) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have p49_16 : m49.regs.get? .x16 = some (c.a.state+word c.a.matrix) := by
    simp (disch := decide) only [m49,advance_known,advance_other,store_other,redirected,proceeded,m49,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have p49_10 : m49.regs.get? .x10 = some (word i <<< 6) := by
    simp (disch := decide) only [m49,advance_known,advance_other,store_other,redirected,proceeded,m49,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining]
  have ex49 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 49 m49) _ (.Regidx 16) (.Regidx 10) (.Regidx 10) .ADD (c.a.state+word c.a.matrix) (word i <<< 6)
    (reg16 _ _ ((prepare_read (by decide)).trans p49_16)) (reg10 _ _ ((prepare_read (by decide)).trans p49_10)) (put10 _ _)
  let m50 := advanceRegister c.base 49 m49 .x10 (c.a.state+word c.a.matrix+(word i <<< 6))
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x10 (c.a.state+word c.a.matrix+(word i <<< 6)) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  refine ⟨m50,(r43 (r44 (r45 (r46 (r47 (r48 (r49 (.done _)))))))),⟨⟨⟨l50.stable,frame1,by rw [show view p m50 = a1 from eq1];exact saved⟩,
    l50.pc,?_⟩,by rw [show view p m50 = a1 from eq1];exact header1,
    by rw [show view p m50 = a1 from eq1];exact prior,by rw [show view p m50 = a1 from eq1];exact rack,
    ?_,?_,?_⟩⟩
  all_goals simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.ptr,h.remaining,id]
  all_goals simp [Args.cell,word]

end Libp2p.OnUnsubscribe.RISCV64
