import Proofs.RpcSubKey

namespace Libp2p.RpcSub

theorem Args.nextTopic (a : Args) (i : Nat) : a.topic (i+1) = a.topic i + 456 := by
  simp [Args.topic,Nat.add_mul,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Geometry.row {a : Args} (g : Geometry a) {i : Nat} (fit : i < a.q.entries.length) :
    a.readWord (a.topic i) := by
  have lim := g.table
  exact Args.access (n:=a.extent) (by simp [Args.buffers]) (by omega)

theorem freeIndex {i j : Nat} {es : List TopicFind.Entry} (h : TopicGet.free i es = some j) :
    ∃ k, ∃ b : k < es.length, j = i+k ∧ es[k].used = false := by
  induction es generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [TopicGet.free] at h
    split at h
    · obtain ⟨k,hk,rfl,u⟩ := ih h
      exact ⟨k+1,by simpa using hk,by omega,by simpa using u⟩
    · rename_i eq
      cases h
      exact ⟨0,by simp,rfl,by simpa using eq⟩

theorem chosen {a : Args} {f : Fields} {i : Nat} (g : Geometry a) (h : choose a.q f = some i) :
    i < a.q.entries.length ∧ (index a.q f = -1 → member a.q i &&& 1 = 0) := by
  unfold choose at h
  split at h
  · split at h
    · contradiction
    obtain ⟨k,hk,rfl,empty⟩ := freeIndex h
    rw [Nat.zero_add]
    exact ⟨hk,fun _ => g.unused k hk empty⟩
  · rename_i found
    cases h
    exact ⟨index_limit found,fun bad => (found bad).elim⟩

end Libp2p.RpcSub
