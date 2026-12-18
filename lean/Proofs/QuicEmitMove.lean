import Proofs.QuicEmitReceipts

namespace Libp2p.QuicEmit

variable {M : Type} (w : Writer M) (a : Addresses) (q : Request)

def edits (e : Edge) (m : M) : M :=
  let s := e.cursor
  match e.op with
  | .tag => w.store m (a.pos q s+24) q.tag
  | .advance h _ => w.store m (a.stream q+360) (s.flight+amount q s h)
  | .closeDone => w.store m (a.pos q s+16) q.wire
  | .returnOk => w.store (w.store m (a.stream q+24) s.flags) a.output 0
  | .returnFull => w.store (w.store m (a.stream q+24) s.flags) a.output 1
  | _ => m

theorem move (e : Edge) (rs : List Record) (m : M)
    (ok : e.ok q) (plain : e.job q = none) :
    memory w a q m (rs ++ e.work q) (e.dst q) = edits w a q e (memory w a q m rs e.src) := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [Edge.job,reduceCtorEq] at plain
  all_goals simp only [memory,Edge.dst,Edge.src,Edge.work,List.append_nil,edits,staged]
  all_goals try rfl
  all_goals simp only [Edge.ok] at ok
  all_goals simp only [reserved,writeRecords,List.foldl_append,List.foldl_cons,List.foldl_nil,
    ok,if_false,if_true]
  all_goals rfl

def setup (e : Edge) (m : M) : M :=
  let s := e.cursor
  match e.op with
  | .handleCall => w.store m (a.pos q s+16) q.conn
  | .takeCall h _ => w.store (w.store m (a.pos q s+16) q.wire) (a.pos q s+24) (amount q s h)
  | _ => m

theorem prepare (e : Edge) (rs : List Record) (m : M) (j : Job)
    (ok : e.ok q) (calling : e.job q = some j) :
    incoming w a q (writeRecords w a.state q m rs) e = setup w a q e (memory w a q m rs e.src) := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [Edge.job,Option.some.injEq,reduceCtorEq] at calling
  all_goals try rfl
  simp only [Edge.ok] at ok
  simp only [setup,memory,Edge.src,staged,reserved,if_pos ok,incoming]

theorem finalMemory (s : Cursor) (m : M) (rs : List Record) (full : Word)
    (out : full = 0 ∨ full = 1) :
    memory w a q m rs ⟨if full = 0 then .done0 else .done1,s⟩ =
      commit w a.state a.output q m ⟨rs,s.flags,full⟩ := by
  rcases out with rfl | rfl <;> rfl

end Libp2p.QuicEmit
