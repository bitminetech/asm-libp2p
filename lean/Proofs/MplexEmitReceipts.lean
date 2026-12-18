import Requirements.MplexEmitReceipts
import Proofs.MplexEmitSchedule

namespace Libp2p.MplexEmit

variable {M : Type} {q : Request} {a : Addresses} {b back stack : Word} {wr : Writer M}

theorem updateAt (e : Edge) (rs : List Record) (m : M)
    (j : Job) (calling : e.job q = some j) :
    updated wr ⟨b,back,stack,a,q,j⟩
      (incoming wr a q (writeRecords wr a.state a.output q m rs) e) =
      memory wr a q m (rs ++ e.work q) (e.dst q) := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [Edge.job,Option.some.injEq,reduceCtorEq] at calling
  all_goals subst j
  all_goals simp only [Edge.work,List.append_nil]
  all_goals try rfl
  simp only [incoming,staged,updated,memory,Edge.src,Edge.dst,emit,writing,payload,Addresses.pos,
    BitVec.add_assoc]

theorem countSlot {load : M → Word → Word} {store : M → Word → Word → M}
    {get : Word → BitVec 8} {put : M → Word → BitVec 8 → M}
    {p arg dst : Word} {t : ChunkTake.Request} {m : M} {marshal : M → M}
    (inside : ∀ n v, load (store n (arg+8) v) (arg+8) = v)
    (outside : ∀ x, later p t x → ∀ n v, load (store n x v) (arg+8) = load n (arg+8))
    (stack : ∀ n, load (marshal n) (arg+8) = load n (arg+8)) :
    load (ChunkTake.reference get put store marshal p arg dst t m) (arg+8) = ChunkTake.count t := by
  have fold (xs : List HeapFree.Edit) (n : M) (sub : ∀ x ∈ xs, x ∈ HeapFree.reference t.heap) :
      load (HeapFree.applyEdits store p n xs) (arg+8) = load n (arg+8) := by
    unfold HeapFree.applyEdits
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih _ (fun y hy => sub y (.tail _ hy))]
      exact outside _ (.inr (.inr (.inr (.inr ⟨x,sub x (.head _),rfl⟩)))) _ _
  have move (n : M) : load (ChunkTake.advance store p arg t n) (arg+8) = ChunkTake.count t := by
    unfold ChunkTake.advance
    rw [outside _ (.inr (.inl rfl)),outside _ (.inl rfl),inside]
  unfold ChunkTake.reference
  split
  · unfold HeapFree.expected
    rw [fold _ _ (fun _ h => h),stack]
    unfold ChunkTake.detach
    split
    · rw [outside _ (.inr (.inr (.inr (.inl rfl)))),outside _ (.inr (.inr (.inl rfl))),move]
    · rw [outside _ (.inr (.inr (.inl rfl))),move]
  · exact move _

end Libp2p.MplexEmit
