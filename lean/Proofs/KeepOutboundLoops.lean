import Proofs.KeepOutboundSearch

namespace Libp2p.KeepOutbound

open Reference.KeepOutbound
set_option maxHeartbeats 1200000

def atCount (x : Input) (i : Nat) : Nat :=
  ((x.peers.take i).filter x.outbound).length

theorem count_bound (x : Input) (i : Nat) : atCount x i ≤ i := by
  unfold atCount
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take];exact Nat.min_le_left _ _)

theorem counted (x : Input) {i : Nat} (hi : i < prefixSize x) :
    ∃ b, Classified x.outbound x.peers i b ∧ atCount x (i+1) = atCount x i + b.toNat := by
  have inside : i < x.peers.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  refine ⟨x.outbound x.peers[i],⟨_,List.getElem?_eq_getElem inside,rfl⟩,?_⟩
  unfold atCount
  rw [List.take_succ_eq_append_getElem inside,List.filter_append,List.length_append]
  cases h : x.outbound x.peers[i] <;> simp [h]

theorem prefixScan (x : Input) {n : Nat} {ps : List Peer}
    (rest : Walk x ⟨.forward,x.peers,prefixSize x,prefixSize x,prefixOutbound x⟩ ps n)
    (i : Nat) (hi : i ≤ prefixSize x) :
    Walk x ⟨.count,x.peers,i,0,atCount x i⟩ ps (n+(prefixSize x-i)) := by
  by_cases endAt : i = prefixSize x
  · subst i
    rw [Nat.sub_self,Nat.add_zero]
    exact .start (count_bound x _) rest
  · obtain ⟨bit,known,plus⟩ := counted x (i:=i) (by omega)
    have tail := prefixScan x rest (i+1) (by omega)
    rw [plus] at tail
    rw [show n + (prefixSize x-i) = n + (prefixSize x-(i+1)) + 1 by omega]
    exact .counted (by omega) (count_bound _ _) bit known tail
termination_by prefixSize x-i

theorem completeWalk (x : Input) :
    ∃ n ≤ x.peers.length + prefixSize x,
      Walk x ⟨.count,x.peers,0,0,0⟩ (adjust x) n := by
  let j := prefixSize x
  let xs := (mark x.outbound (x.peers.take j) 0).reverse
  let ys := mark x.outbound (x.peers.drop j) j
  have amount : (positions false xs).length = (inboundPrefix x).length := by
    simp [positions,xs,mark,j,inboundPrefix,List.filter_reverse,List.filter_map,Function.comp_def]
  have limit : prefixOutbound x ≤ j := count_bound x j
  have account : prefixOutbound x + (positions false xs).length = j := by
    rw [amount,inboundPrefix_length]
    unfold j at *
    omega
  obtain ⟨back,front,valid₁,valid₂,size⟩ := initialCursors x
  obtain ⟨n,bound,path⟩ := forwardScan x ys xs x.peers j j (prefixOutbound x)
    .rfl back front valid₁ valid₂ (Nat.le_refl _) (Nat.le_refl _) size account
  change Walk x _ ((scanInitial x).foldl exchange x.peers) n at path
  rw [scan_result] at path
  have total : j + ys.length = x.peers.length := size
  refine ⟨n+(prefixSize x-0),by omega,?_⟩
  exact prefixScan x path 0 (Nat.zero_le _)

end Libp2p.KeepOutbound
