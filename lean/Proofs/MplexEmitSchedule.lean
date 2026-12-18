import Proofs.MplexEmitBounds

namespace Libp2p.MplexEmit

def prepend (rs : List Record) (r : Result) : Result := {r with records := rs ++ r.records}

inductive Plan (q : Request) : Spot → List Edge → Result → Prop
  | done (s : Cursor) : Plan q ⟨.done,s⟩ [] (stop s)
  | step (e : Edge) {es r} (ok : e.ok q) (rest : Plan q (e.dst q) es r) :
      Plan q e.src (e::es) (prepend (e.work q) r)

variable (q : Request) (s : Cursor)

theorem leavePlan : Plan q ⟨.out,s⟩ (leave s) (stop s) :=
  .step ⟨.leave,s⟩ trivial (.done s)

theorem markPlan : Plan q ⟨.mark,s⟩ (mark s) ⟨[],closeFlags s.flags,s.used⟩ ∧
    (mark s).length = 2 := by
  unfold mark closeFlags
  split
  · rename_i h
    exact ⟨.step ⟨.both,s⟩ h (leavePlan q _),rfl⟩
  · rename_i h
    by_cases remote : bit s.flags 64
    · rw [if_pos remote]
      exact ⟨.step ⟨.remote,s⟩ ⟨remote,fun x => h ⟨remote,x⟩⟩ (leavePlan q _),rfl⟩
    rw [if_neg remote]
    exact ⟨.step ⟨.one,s⟩ remote (leavePlan q _),rfl⟩

theorem finalPlan : Plan q ⟨.finish,s⟩ (finalSteps q s) (finish q s) ∧
    (finalSteps q s).length ≤ 4 := by
  unfold finalSteps finish
  by_cases h : needsClose s
  · rw [if_pos h,if_pos h]
    by_cases short : s.room q < 16
    · rw [if_pos short,if_pos short]
      exact ⟨.step ⟨.closeFull,s⟩ ⟨h,short⟩ (leavePlan q s),by simp [leave]⟩
    rw [if_neg short,if_neg short]
    have m := markPlan q (finCursor q s)
    exact ⟨.step ⟨.closeCall,s⟩ ⟨h,short⟩ (.step ⟨.closeDone,s⟩ short m.1),by simp [m.2]⟩
  rw [if_neg h,if_neg h]
  have m := markPlan q s
  refine ⟨?_,by simp [m.2]⟩
  by_cases first : bit s.flags 8
  · rw [if_pos first]
    exact .step ⟨.finSent,s⟩ ⟨first,Classical.byContradiction fun x => h ⟨first,x⟩⟩ m.1
  rw [if_neg first]
  exact .step ⟨.noFin,s⟩ first m.1

theorem loopPlan (small : (s.room q).toNat ≤ 65535) (fuel : Nat) (bound : (s.room q).toNat / 2 < fuel) :
    Plan q ⟨.loop,s⟩ (loopSteps q s fuel) (drain q s fuel) ∧
    (loopSteps q s fuel).length ≤ 5 + 4*fuel := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rw [loopSteps,drain]
    cases head : s.queue with
    | nil =>
      have f := finalPlan q s
      exact ⟨.step ⟨.empty,s⟩ head f.1,by simp only [List.length_cons]; omega⟩
    | cons h xs =>
      simp only
      by_cases short : s.room q < 17
      · rw [if_pos short,if_pos short]
        exact ⟨.step ⟨.dataFull h xs,s⟩ ⟨head,short⟩ (leavePlan q s),by simp [leave]; omega⟩
      rw [if_neg short,if_neg short]
      have less := lessRoom q s h xs small short
      obtain ⟨rest,cost⟩ := ih (afterWrite q s h xs) (by omega) (by omega)
      exact ⟨.step ⟨.writeCall h xs,s⟩ ⟨head,short⟩
        (.step ⟨.publish h xs,s⟩ ⟨head,short⟩
        (.step ⟨.takeCall h xs,s⟩ ⟨head,short⟩
        (.step ⟨.advance h xs,s⟩ ⟨head,short⟩ rest))),by simp only [List.length_cons]; omega⟩

theorem sendPlan (transport : q.capacity.toNat ≤ 65535) (cap : s.used ≤ q.capacity) :
    Plan q ⟨.loop,s⟩ (sendSteps q s) (send q s) ∧
    (sendSteps q s).length ≤ 5 + 4*(q.capacity.toNat/2+1) := by
  have small : (s.room q).toNat ≤ 65535 := by
    rw [Cursor.room, BitVec.toNat_sub_of_le cap]
    omega
  have path := loopPlan q s small _ (Nat.lt_succ_self _)
  refine ⟨path.1, Nat.le_trans path.2 ?_⟩
  rw [Cursor.room,BitVec.toNat_sub_of_le cap]
  omega

theorem openedFits (cap : s.used ≤ q.capacity) (fits : ¬s.room q < 48) :
    (opened q s).used ≤ q.capacity := by
  have h : 48 ≤ (s.room q).toNat := Nat.le_of_not_lt fits
  rw [Cursor.room,BitVec.toNat_sub_of_le cap] at h
  have size := openSize q
  simp only [opened,BitVec.le_def,BitVec.toNat_add]
  have := Nat.mod_le (s.used.toNat+(Header.size q (openHeader q)).toNat) (2^64)
  exact Nat.le_trans (Nat.mod_le ..) (by omega)

theorem schedule (transport : q.capacity.toNat ≤ 65535) (cap : s.used ≤ q.capacity) :
    Plan q ⟨.entry,s⟩ (route q s) (reference q s) ∧ (route q s).length ≤ budget q := by
  unfold route reference budget openSteps
  by_cases rst : bit s.flags 32
  · rw [if_pos rst,if_pos rst]
    by_cases short : s.room q < 16
    · rw [if_pos short,if_pos short]
      exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.resetFull,s⟩ ⟨rst,short⟩ (leavePlan q s)),by simp [leave]; omega⟩
    rw [if_neg short,if_neg short]
    exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.resetCall,s⟩ ⟨rst,short⟩
      (.step ⟨.resetDone,s⟩ short (leavePlan q _))),by simp [leave]; omega⟩
  rw [if_neg rst,if_neg rst]
  by_cases newStream : bit s.flags 2
  · rw [if_pos newStream,if_pos newStream]
    by_cases short : s.room q < 48
    · rw [if_pos short,if_pos short]
      exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst
        (.step ⟨.openFull,s⟩ ⟨newStream,short⟩ (leavePlan q s))),by simp [leave]; omega⟩
    rw [if_neg short,if_neg short]
    obtain ⟨p,l⟩ := sendPlan q (opened q s) transport (openedFits q s cap short)
    refine ⟨?_,by simp only [List.length_cons]; omega⟩
    exact .step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst (.step ⟨.openCall,s⟩ ⟨newStream,short⟩
      (.step ⟨.openDone,s⟩ short p)))
  rw [if_neg newStream,if_neg newStream]
  obtain ⟨p,l⟩ := sendPlan q s transport cap
  exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst (.step ⟨.ready,s⟩ newStream p)),
    by simp only [List.length_cons]; omega⟩

end Libp2p.MplexEmit
