import Requirements.QuicEmit
import Proofs.QuicEmitProgress

namespace Libp2p.QuicEmit

def prepend (rs : List Record) (r : Result) : Result := {r with records := rs ++ r.records}

inductive Plan (q : Request) : Spot → List Edge → Result → Prop
  | done0 (s : Cursor) : Plan q ⟨.done0,s⟩ [] (stop s)
  | done1 (s : Cursor) : Plan q ⟨.done1,s⟩ [] (blocked s)
  | step (e : Edge) {es r} (ok : e.ok q) (rest : Plan q (e.dst q) es r) :
      Plan q e.src (e::es) (prepend (e.work q) r)

variable (q : Request) (s : Cursor)

theorem successPlan : Plan q ⟨.ok,s⟩ (success s) (stop s) :=
  .step ⟨.success,s⟩ trivial (.step ⟨.returnOk,s⟩ trivial (.done0 s))

theorem failedPlan : Plan q ⟨.full,s⟩ (failed s) (blocked s) :=
  .step ⟨.blocked,s⟩ trivial (.step ⟨.returnFull,s⟩ trivial (.done1 s))

theorem deadPlan : Plan q ⟨.dead,s⟩ (die s) ⟨[],s.flags ||| 256,0⟩ :=
  .step ⟨.kill,s⟩ trivial (successPlan q _)

theorem markPlan : Plan q ⟨.mark,s⟩ (mark s) ⟨[],closeFlags s.flags,0⟩ ∧
    (mark s).length = 3 := by
  unfold mark closeFlags
  split
  · rename_i h
    exact ⟨.step ⟨.both,s⟩ h (successPlan q _),rfl⟩
  · rename_i h
    exact ⟨.step ⟨.one,s⟩ h (successPlan q _),rfl⟩

theorem finalPlan : Plan q ⟨.finish,s⟩ (finalSteps s) (finish q s) ∧
    (finalSteps s).length ≤ 5 := by
  unfold finalSteps finish
  by_cases h : needsClose s
  · rw [if_pos h,if_pos h]
    by_cases fits : (closing s).enough
    · rw [if_pos fits,if_pos fits]
      have m := markPlan q {s with flags := s.flags ||| 16}
      exact ⟨.step ⟨.closeCall,s⟩ h (.step ⟨.closeDone,s⟩ fits m.1),by rw [List.length_cons,List.length_cons,m.2]; decide⟩
    · rw [if_neg fits,if_neg fits]
      exact ⟨.step ⟨.closeCall,s⟩ h (.step ⟨.closeFull,s⟩ fits (failedPlan q s)),by simp [failed]⟩
  rw [if_neg h,if_neg h]
  have m := markPlan q s
  refine ⟨?_,by simp [m.2]⟩
  by_cases first : bit s.flags 8
  · rw [if_pos first]
    exact .step ⟨.finSent,s⟩ ⟨first,Classical.byContradiction fun x => h ⟨first,x⟩⟩ m.1
  rw [if_neg first]
  exact .step ⟨.noFin,s⟩ first m.1

theorem loopPlan (fuel : Nat) (valid : QRoom.EventListCapacity s.header)
    (bound : s.room.toNat/32 < fuel) :
    Plan q ⟨.loop,s⟩ (loopSteps q s fuel) (drain q s fuel) ∧
    (loopSteps q s fuel).length ≤ 6 + 4*fuel := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    rw [loopSteps,drain]
    cases head : s.queue with
    | nil =>
      have fin := finalPlan q s
      exact ⟨.step ⟨.empty,s⟩ head fin.1,by simp only [List.length_cons]; omega⟩
    | cons h rest =>
      dsimp only
      by_cases window : q.window ≤ s.flight
      · rw [if_pos window,if_pos window]
        exact ⟨.step ⟨.stalled h rest,s⟩ ⟨head,window⟩ (successPlan q s),by simp [success]; omega⟩
      rw [if_neg window,if_neg window]
      by_cases room : s.room ≤ 40
      · rw [if_pos room,if_pos room]
        exact ⟨.step ⟨.roomCall h rest,s⟩ ⟨head,window⟩
          (.step ⟨.roomFull h rest,s⟩ ⟨head,room⟩ (failedPlan q s)),by simp [failed]; omega⟩
      have fit := write_fits q s h valid room
      rw [if_neg room,if_neg room,if_pos fit]
      have dec := progress (q:=q) (h:=h) (rest:=rest) valid bound room
      have next := ih _ dec.1 dec.2
      exact ⟨.step ⟨.roomCall h rest,s⟩ ⟨head,window⟩
        (.step ⟨.writeCall h rest,s⟩ ⟨head,room⟩
          (.step ⟨.takeCall h rest,s⟩ ⟨head,room,fit⟩
            (.step ⟨.advance h rest,s⟩ ⟨head,room,fit⟩ next.1))),
        by simp only [List.length_cons]; omega⟩

theorem sendPlan (valid : QRoom.EventListCapacity s.header) :
    Plan q ⟨.send,s⟩ (sendSteps q s) (send q s) ∧
    (sendSteps q s).length ≤ 7 + 4*(s.room.toNat/32 + 1) := by
  unfold sendSteps send
  split
  · rename_i h
    exact ⟨.step ⟨.waitWire,s⟩ h (successPlan q s),by simp [success]; omega⟩
  · rename_i h
    have loop := loopPlan q s (s.room.toNat/32+1) valid (Nat.lt_succ_self _)
    exact ⟨.step ⟨.ready,s⟩ h loop.1, by rw [List.length_cons]; omega⟩

theorem schedule (valid : QRoom.EventListCapacity s.header) :
    Plan q ⟨.entry,s⟩ (route q s) (reference q s) ∧
    (route q s).length ≤ budget s := by
  unfold route reference budget
  by_cases rst : bit s.flags 32
  · rw [if_pos rst,if_pos rst]
    by_cases wire : q.wire = 0
    · rw [if_pos wire,if_pos wire]
      exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.resetting,s⟩ rst
        (.step ⟨.unbound,s⟩ wire (deadPlan q s))),by simp [die,success]; omega⟩
    rw [if_neg wire,if_neg wire]
    by_cases fits : (reset q s).fits
    · rw [if_pos fits,if_pos fits]
      exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.resetting,s⟩ rst
        (.step ⟨.resetCall,s⟩ wire (.step ⟨.resetDone,s⟩ fits (deadPlan q s)))),
        by simp [die,success]; omega⟩
    rw [if_neg fits,if_neg fits]
    exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.resetting,s⟩ rst
      (.step ⟨.resetCall,s⟩ wire (.step ⟨.resetFull,s⟩ fits (failedPlan q s)))),
      by simp [failed]; omega⟩
  rw [if_neg rst,if_neg rst]
  by_cases syn : bit s.flags 2
  · rw [if_pos syn,if_pos syn]
    by_cases fits : (opening s).enough
    · rw [if_pos fits,if_pos fits]
      have more := bumped s 32 valid fits rfl
      have next := sendPlan q (opened s) more.1
      have lt : (opened s).room.toNat + 32 = s.room.toNat := more.2
      exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst
        (.step ⟨.openCall,s⟩ syn (.step ⟨.handleCall,s⟩ fits (.step ⟨.tag,s⟩ fits next.1)))),
        by simp only [List.length_cons]; omega⟩
    rw [if_neg fits,if_neg fits]
    exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst
      (.step ⟨.openCall,s⟩ syn (.step ⟨.openFull,s⟩ fits (failedPlan q s)))),
      by simp [failed]; omega⟩
  rw [if_neg syn,if_neg syn]
  have next := sendPlan q s valid
  exact ⟨.step ⟨.start,s⟩ trivial (.step ⟨.normal,s⟩ rst
    (.step ⟨.openedAlready,s⟩ syn next.1)), by simp only [List.length_cons]; omega⟩

end Libp2p.QuicEmit
