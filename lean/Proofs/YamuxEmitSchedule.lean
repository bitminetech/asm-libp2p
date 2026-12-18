import Requirements.YamuxEmit

namespace Libp2p.YamuxEmit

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
    exact ⟨.step ⟨.one,s⟩ h (leavePlan q _),rfl⟩

theorem finalPlan : Plan q ⟨.finish,s⟩ (finalSteps q s) (finish q s) ∧
    (finalSteps q s).length ≤ 4 := by
  unfold finalSteps finish
  by_cases h : needsClose s
  · rw [if_pos h,if_pos h]
    by_cases short : s.room q < 12
    · rw [if_pos short,if_pos short]
      exact ⟨.step ⟨.closeFull,s⟩ ⟨h,short⟩ (leavePlan q s),by simp [leave]⟩
    rw [if_neg short,if_neg short]
    have m := markPlan q (finCursor s)
    exact ⟨.step ⟨.closeCall,s⟩ ⟨h,short⟩ (.step ⟨.closeDone,s⟩ short m.1),by simp [m.2]⟩
  rw [if_neg h,if_neg h]
  have m := markPlan q s
  refine ⟨?_,by simp [m.2]⟩
  by_cases first : bit s.flags 8
  · rw [if_pos first]
    exact .step ⟨.finSent,s⟩ ⟨first,Classical.byContradiction fun x => h ⟨first,x⟩⟩ m.1
  rw [if_neg first]
  exact .step ⟨.noFin,s⟩ first m.1

theorem lessRoom (h : Chunk) (xs : List Chunk) (fits : ¬s.room q < 13) :
    ((afterWrite q s h xs).room q).toNat + 12 ≤ (s.room q).toNat := by
  let n := ChunkTake.count (take q s h)
  have count : n ≤ s.room q - 12 := by
    have cap : offer q s ≤ s.room q - 12 := by
      simp only [offer]
      split
      · exact BitVec.le_of_lt (by assumption)
      · exact BitVec.le_refl _
    have lim : n ≤ offer q s := by
      unfold n ChunkTake.count
      split
      · exact BitVec.le_of_lt (by assumption)
      · exact BitVec.le_refl _
    exact BitVec.le_trans lim cap
  have enough : (12 : Word) ≤ s.room q := by
    have : 13 ≤ (s.room q).toNat := Nat.le_of_not_lt fits
    change 12 ≤ (s.room q).toNat
    omega
  have sub : (afterWrite q s h xs).room q = s.room q - 12 - n := by
    change q.capacity - (s.used + 12 + n) = q.capacity - s.used - 12 - n
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [sub,BitVec.toNat_sub_of_le count,BitVec.toNat_sub_of_le enough]
  have : 12 ≤ (s.room q).toNat := enough
  change (s.room q).toNat - 12 - n.toNat + 12 ≤ _
  omega

theorem loopPlan (fuel : Nat) (bound : (s.room q).toNat / 12 < fuel) :
    Plan q ⟨.loop,s⟩ (loopSteps q s fuel) (drain q s fuel) ∧
    (loopSteps q s fuel).length ≤ 5 + 3*fuel := by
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
      by_cases stall : s.credit = 0
      · rw [if_pos stall,if_pos stall]
        exact ⟨.step ⟨.stalled h xs,s⟩ ⟨head,stall⟩ (leavePlan q s),by simp [leave]; omega⟩
      rw [if_neg stall,if_neg stall]
      by_cases short : s.room q < 13
      · rw [if_pos short,if_pos short]
        exact ⟨.step ⟨.dataFull h xs,s⟩ ⟨head,stall,short⟩ (leavePlan q s),by simp [leave]; omega⟩
      rw [if_neg short,if_neg short]
      have less := lessRoom q s h xs short
      obtain ⟨rest,cost⟩ := ih (afterWrite q s h xs) (by omega)
      exact ⟨.step ⟨.takeCall h xs,s⟩ ⟨head,stall,short⟩
        (.step ⟨.writeCall h xs,s⟩ ⟨head,stall,short⟩
        (.step ⟨.advance h xs,s⟩ ⟨head,stall,short⟩ rest)),by simp only [List.length_cons]; omega⟩

theorem sendPlan (cap : s.used ≤ q.capacity) :
    Plan q ⟨.loop,s⟩ (sendSteps q s) (send q s) ∧
    (sendSteps q s).length ≤ 5 + 3*(q.capacity.toNat/12+1) := by
  have path := loopPlan q s _ (Nat.lt_succ_self _)
  refine ⟨path.1, Nat.le_trans path.2 ?_⟩
  rw [Cursor.room,BitVec.toNat_sub_of_le cap]
  omega

theorem roomForHeader (cap : s.used ≤ q.capacity) (fits : ¬s.room q < 12) :
    s.used+12 ≤ q.capacity := by
  have h : 12 ≤ (s.room q).toNat := Nat.le_of_not_lt fits
  rw [Cursor.room,BitVec.toNat_sub_of_le cap] at h
  rw [BitVec.le_def,BitVec.toNat_add]
  exact Nat.le_trans (Nat.mod_le ..) (by change s.used.toNat+12 ≤ _; omega)

theorem updatePlan (cap : s.used ≤ q.capacity) :
    Plan q ⟨.window,s⟩ (updateSteps q s) (update q s) ∧
    (updateSteps q s).length ≤ 7 + 3*(q.capacity.toNat/12+1) := by
  unfold updateSteps update
  by_cases small : s.pending < 65536
  · rw [if_pos small,if_pos small]
    obtain ⟨p,l⟩ := sendPlan q s cap
    exact ⟨.step ⟨.small,s⟩ small p,by rw [List.length_cons]; omega⟩
  rw [if_neg small,if_neg small]
  by_cases short : s.room q < 12
  · rw [if_pos short,if_pos short]
    exact ⟨.step ⟨.updateFull,s⟩ ⟨small,short⟩ (leavePlan q s),by simp [leave]; omega⟩
  rw [if_neg short,if_neg short]
  obtain ⟨p,l⟩ := sendPlan q (granted s) (roomForHeader q s cap short)
  exact ⟨.step ⟨.updateCall,s⟩ ⟨small,short⟩ (.step ⟨.updateDone,s⟩ short p),by simp only [List.length_cons]; omega⟩

theorem schedule (cap : s.used ≤ q.capacity) :
    Plan q ⟨.entry,s⟩ (route q s) (reference q s) ∧ (route q s).length ≤ budget q := by
  unfold route reference budget openSteps
  by_cases rst : bit s.flags 32
  · rw [if_pos rst,if_pos rst]
    by_cases short : s.room q < 12
    · rw [if_pos short,if_pos short]
      exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.resetFull,s⟩ ⟨rst,short⟩ (leavePlan q s)),by simp [leave]; omega⟩
    rw [if_neg short,if_neg short]
    exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.resetCall,s⟩ ⟨rst,short⟩
      (.step ⟨.resetDone,s⟩ short (leavePlan q _))),by simp [leave]; omega⟩
  rw [if_neg rst,if_neg rst]
  by_cases newStream : bit s.flags 6
  · rw [if_pos newStream,if_pos newStream]
    by_cases short : s.room q < 12
    · rw [if_pos short,if_pos short]
      exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst
        (.step ⟨.openFull,s⟩ ⟨newStream,short⟩ (leavePlan q s))),by simp [leave]; omega⟩
    rw [if_neg short,if_neg short]
    obtain ⟨p,l⟩ := updatePlan q (opened s) (roomForHeader q s cap short)
    refine ⟨?_,by simp only [List.length_cons]; omega⟩
    by_cases ack : bit s.flags 4
    · rw [if_pos ack]
      exact .step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst (.step ⟨.openCall,s⟩ ⟨newStream,short⟩
        (.step ⟨.ack,s⟩ ⟨ack,short⟩ p)))
    rw [if_neg ack]
    exact .step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst (.step ⟨.openCall,s⟩ ⟨newStream,short⟩
      (.step ⟨.synOnly,s⟩ ⟨ack,short⟩ p)))
  rw [if_neg newStream,if_neg newStream]
  obtain ⟨p,l⟩ := updatePlan q s cap
  exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst (.step ⟨.ready,s⟩ newStream p)),
    by simp only [List.length_cons]; omega⟩

end Libp2p.YamuxEmit
