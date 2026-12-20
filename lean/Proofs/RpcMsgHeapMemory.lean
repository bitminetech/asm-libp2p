import Proofs.RpcMsgHeapPlan

namespace Libp2p.RpcMsg
open Arm64
set_option maxHeartbeats 3000000
variable {a : Args} {f : Fields} {frame h : Word} {j : Nat} {m t s : Memory}

theorem Pending.scratch (result : Word) (h0 : Pending a frame m f j h)
    (len : (topic a.q f).length ≤ 256) :
    Pending a frame (m.write64 (frame+472) result) f j h := by
  constructor
  · rw [readAt _ frame 472 48 _ (by decide) (by decide) (by decide)];exact h0.owner
  · rw [readAt _ frame 472 72 _ (by decide) (by decide) (by decide)];exact h0.offset
  · rw [readAt _ frame 472 80 _ (by decide) (by decide) (by decide)];exact h0.length
  · rw [readAt _ frame 472 96 _ (by decide) (by decide) (by decide)];exact h0.target
  · rw [readAt _ frame 472 104 _ (by decide) (by decide) (by decide)];exact h0.ticket
  · rw [readAt _ frame 472 128 _ (by decide) (by decide) (by decide)];exact h0.topicLen
  · rw [readAt _ frame 472 464 _ (by decide) (by decide) (by decide)];exact h0.topicId
  · rw [readAt _ frame 472 480 _ (by decide) (by decide) (by decide)];exact h0.dest
  · rw [readAt _ frame 472 488 _ (by decide) (by decide) (by decide)];exact h0.sizeAt
  · rw [readAt _ frame 472 496 _ (by decide) (by decide) (by decide)];exact h0.count
  · exact h0.name.congr (keepStore _ _ (separateOffsets (i:=472) (j:=208) _ (by decide) (by omega) (by omega)))


theorem Metadata.rest {x xs} (ok : Metadata a (x::xs)) : Metadata a xs :=
  fun y hy => ok y (List.mem_cons_of_mem _ hy)

theorem Metadata.effect {xs : List HeapAlloc.Edit} (ok : Metadata a xs) (out : Word) (m : Memory) :
    let n := HeapAlloc.applyEdits Memory.write64 a.state out m xs
    Except m n (covers a.state a.extent) ∧ Unchanged m n (a.state+word a.q.offset) a.q.bytes.length := by
  induction xs generalizing m with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨i,eq,span,sep⟩ := ok e (by simp)
    change Except m (HeapAlloc.applyEdits _ _ _ (m.write64 _ e.2) xs) _ ∧
      Unchanged m (HeapAlloc.applyEdits _ _ _ (m.write64 _ e.2) xs) _ _
    rw [eq]
    obtain ⟨state,data⟩ := ih ok.rest (m.write64 (a.state+word i) e.2)
    exact ⟨fun x no => (state x no).trans (Except.store _ _ _ _ (fun hx => no (hx.slice span))),
      (keepStore _ _ sep.flip).trans data⟩

def heapView (a : Args) (frame : Word) (f : Fields) (m : Memory) :=
  HeapAlloc.expected Memory.write64 a.state (frame+472) (messageHeap a.q f) m

def afterHeap (a : Args) (f : Fields) (m : Memory) :=
  allocate Memory.write64 a.state (messageHeap a.q f) m

theorem heapEffect (g : Geometry a) (b : Bounded a.q.bytes.length f) (m : Memory) (frame : Word) :
    let t := m.write64 (frame+472) (heapResult (messageHeap a.q f))
    Except t (heapView a frame f m) (covers a.state a.extent) ∧
      Unchanged t (heapView a frame f m) (a.state+word a.q.offset) a.q.bytes.length := by
  obtain ⟨tail,eq,ok,_⟩ := heapPlan g b
  unfold heapView HeapAlloc.expected
  rw [eq]
  exact ok.effect _ _

theorem heapPublic (g : Geometry a) (w : Workspace a frame)
    (b : Bounded a.q.bytes.length f) (safe : Untouched a s m) :
    Untouched a (afterHeap a f s) (heapView a frame f m) := by
  have fold (xs : List HeapAlloc.Edit) (ok : Metadata a xs) (u t : Memory) (same : Untouched a u t) :
      Untouched a (xs.foldl (fun n e => e.1.elim n (fun i => n.write64 (a.state+word i) e.2)) u)
        (HeapAlloc.applyEdits Memory.write64 a.state (frame+472) t xs) := by
    induction xs generalizing u t with
    | nil => exact same
    | cons x xs ih =>
      obtain ⟨i,eq,_⟩ := ok x (by simp)
      rw [HeapAlloc.applyEdits,List.foldl_cons,List.foldl_cons,eq]
      exact ih ok.rest _ _ (same.store _ _)
  obtain ⟨tail,eq,ok,_⟩ := heapPlan g b
  unfold afterHeap allocate heapView HeapAlloc.expected
  rw [eq]
  exact fold tail ok s _ (safe.trans (w.write _ 472 (by decide) (by decide) (by decide) _))

end Libp2p.RpcMsg
