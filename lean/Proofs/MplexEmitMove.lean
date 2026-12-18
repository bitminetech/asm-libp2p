import Proofs.MplexEmitReceipts

namespace Libp2p.MplexEmit

variable {M : Type} (w : Writer M) (a : Addresses) (q : Request)

def edits (e : Edge) (m : M) : M :=
  let s := e.cursor
  match e.op with
  | .resetDone => w.put m (a.pos q s) (Header.bytes q (resetHeader s))
  | .openDone => w.put (w.put m (a.pos q s) (Header.bytes q (openHeader q)))
      (a.pos q s + Header.size q (openHeader q)) (name q)
  | .publish h _ => w.put m (a.pos q s) (Header.bytes q (dataHeader q s h))
  | .closeDone => w.put m (a.pos q s) (Header.bytes q (closeHeader s))
  | .leave => w.store (w.store m (a.stream q+24) s.flags) a.receipt s.used
  | _ => m

theorem move (e : Edge) (rs : List Record) (m : M)
    (_ok : e.ok q) (plain : e.job q = none) :
    memory w a q m (rs ++ e.work q) (e.dst q) = edits w a q e (memory w a q m rs e.src) := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [Edge.job,reduceCtorEq] at plain
  all_goals simp only [memory,Edge.dst,Edge.src,Edge.work,List.append_nil,edits,staged]
  all_goals try rfl
  all_goals simp only [writeRecords,List.foldl_append,List.foldl_cons,List.foldl_nil]
  all_goals rfl

theorem prepare (e : Edge) (rs : List Record) (m : M) :
    incoming w a q (writeRecords w a.state a.output q m rs) e = memory w a q m rs e.src := by
  obtain ⟨op,s⟩ := e
  cases op <;> rfl

theorem finalMemory (s : Cursor) (m : M) (rs : List Record) :
    memory w a q m rs ⟨.done,s⟩ =
      commit w a.state a.output a.receipt q m ⟨rs,s.flags,s.used⟩ := rfl

end Libp2p.MplexEmit
