import Proofs.YamuxEmitReceipts

namespace Libp2p.YamuxEmit

variable {M : Type} (w : Writer M) (a : Addresses) (q : Request)

def edits (e : Edge) (m : M) : M :=
  let s := e.cursor
  match e.op with
  | .resetDone => w.put m (a.pos q s) (Header.bytes q (Record.reset (s.pos q)).header)
  | .ack => w.store (w.put m (a.pos q s) (Header.bytes q (opening q s).header))
      (a.connection q+1536) (s.backlog-1)
  | .synOnly => w.put m (a.pos q s) (Header.bytes q (opening q s).header)
  | .updateDone => w.store (w.store (w.put m (a.pos q s) (Header.bytes q (grant q s).header))
      (a.stream q+72) (s.receive+s.pending)) (a.stream q+80) 0
  | .advance h _ => w.store (w.put m (a.pos q s) (Header.bytes q (writing q s h).header))
      (a.stream q+64) (s.credit-ChunkTake.count (take q s h))
  | .closeDone => w.put m (a.pos q s) (Header.bytes q (Record.finish (s.pos q)).header)
  | .leave => w.store (w.store m (a.stream q+24) s.flags) a.receipt s.used
  | _ => m

theorem move (e : Edge) (rs : List Record) (m : M)
    (ok : e.ok q) (plain : e.job q = none) :
    memory w a q m (rs ++ e.work q) (e.dst q) = edits w a q e (memory w a q m rs e.src) := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [Edge.job,reduceCtorEq] at plain
  all_goals simp only [memory,Edge.dst,Edge.src,Edge.work,List.append_nil,edits,staged]
  all_goals try rfl
  all_goals simp only [Edge.ok] at ok
  all_goals simp only [writeRecords,List.foldl_append,List.foldl_cons,List.foldl_nil]
  all_goals try rfl
  · simp only [opening,ok.1,decide_true,emit,if_true]; rfl
  · simp only [opening,ok.1,decide_false,emit,Bool.false_eq_true,if_false]; rfl

theorem prepare (e : Edge) (rs : List Record) (m : M) :
    incoming w a q (writeRecords w a.state a.output q m rs) e = memory w a q m rs e.src := by
  obtain ⟨op,s⟩ := e
  cases op <;> rfl

theorem finalMemory (s : Cursor) (m : M) (rs : List Record) :
    memory w a q m rs ⟨.done,s⟩ =
      commit w a.state a.output a.receipt q m ⟨rs,s.flags,s.used⟩ := rfl

end Libp2p.YamuxEmit
