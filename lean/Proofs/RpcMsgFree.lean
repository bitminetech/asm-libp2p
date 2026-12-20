import Proofs.RpcMsgKey

namespace Libp2p.RpcMsg

theorem nextSlot (a : Args) (i : Nat) :
    a.state + slot a.q (i+1) = a.state + slot a.q i + 96 := by
  simp [slot,Nat.add_mul,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Geometry.slotBound {a : Args} (g : Geometry a) {i : Nat} (fit : i < a.q.heads.length) :
    (a.q.pending + i*96) + 96 ≤ a.extent := by
  have := g.pendingSpan
  have stop := g.heapEnd
  unfold HeapAlloc.Request.extent at stop
  omega

theorem Geometry.row {a : Args} (g : Geometry a) {i : Nat} (fit : i < a.q.heads.length) :
    a.readWord (a.state + slot a.q i) := by
  have lim := g.slotBound fit
  exact Args.access (n:=a.extent) (by simp [Args.buffers]) (by omega)

theorem vacantIndex {i j : Nat} {h : Word} {es : List Word} (found : free i es = some (j,h)) :
    i ≤ j ∧ j < i + es.length ∧ h >>> 32 = 0 := by
  induction es generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [free] at found
    rw [List.length_cons]
    split at found
    · rename_i eq
      cases found
      exact ⟨by omega,by omega,eq⟩
    · obtain ⟨_,_,eq⟩ := ih found
      exact ⟨by omega,by omega,eq⟩

end Libp2p.RpcMsg
