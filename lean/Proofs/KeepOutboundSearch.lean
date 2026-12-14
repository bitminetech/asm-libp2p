import Proofs.KeepOutboundWalk

namespace Libp2p.KeepOutbound

open Reference.KeepOutbound
set_option maxHeartbeats 1200000

def Scans (x : Input) (ys : List MarkedPosition) : Prop :=
  ∀ (xs : List MarkedPosition) (ps : List Peer) (i j total : Nat),
    ps.Perm x.peers → Backward j xs → Forward i ys →
    Unvisited x.outbound ps xs → Unvisited x.outbound ps ys →
    j ≤ prefixSize x → prefixSize x ≤ i → i + ys.length = x.peers.length →
    total + (positions false xs).length = prefixSize x →
    ∃ n ≤ j + ys.length, Walk x ⟨.forward,ps,i,j,total⟩
      ((scanPlan (x.quota-total) xs ys).foldl exchange ps) n

theorem reverseScan {x : Input} {ys : List MarkedPosition} (resume : Scans x ys)
    (xs : List MarkedPosition) (ps : List Peer) (i j total : Nat)
    (perm : ps.Perm x.peers) (back : Backward j xs) (front : Forward (i+1) ys)
    (unseen : Unvisited x.outbound ps xs) (later : Unvisited x.outbound ps ys)
    (left : j ≤ prefixSize x) (right : prefixSize x ≤ i)
    (tail : i+1 + ys.length = x.peers.length)
    (account : total + (positions false xs).length = prefixSize x)
    (need : total < x.quota) :
    ∃ n ≤ j + ys.length, Walk x ⟨.reverse,ps,i,j,total⟩
      (searchResult (x.quota-total) i xs ys ps) n := by
  induction xs generalizing j with
  | nil =>
    have endAt := backward_nil back
    subst j
    exact ⟨0,Nat.zero_le _,.full ⟨perm,by dsimp;omega,right,by dsimp;omega,left,need⟩⟩
  | cons point xs ih =>
    obtain ⟨k,b⟩ := point
    obtain ⟨eq,rest⟩ := backward_head back
    subst j
    have valid : Valid x ⟨.reverse,ps,i,k+1,total⟩ :=
      ⟨perm,by dsimp;omega,right,by dsimp;omega,left,need⟩
    have known := unvisited_first unseen
    have pending := unvisited_tail unseen
    cases b with
    | true =>
      have same : total + (positions false xs).length = prefixSize x := by
        simpa [positions] using account
      obtain ⟨n,bound,walk⟩ := ih k rest pending (by omega) same
      exact ⟨n+1,by omega,.retain valid known walk⟩
    | false =>
      have inc : total+1 + (positions false xs).length = prefixSize x := by
        simp [positions] at account ⊢
        omega
      obtain ⟨first,second⟩ := stillUnvisited rest front (by omega) pending later
      obtain ⟨n,bound,walk⟩ := resume xs (exchange ps (k,i)) (i+1) k (total+1)
        ((exchange_perm _ _).trans perm) rest front first second (by omega) (by omega) tail inc
      have diff : x.quota - (total+1) = x.quota-total-1 := by omega
      rw [diff] at walk
      exact ⟨n+1,by omega,.swap valid known (by omega) walk⟩

theorem forwardScan (x : Input) (ys : List MarkedPosition) : Scans x ys := by
  induction ys with
  | nil =>
    intro xs ps i j total perm _ _ _ _ left right size account
    simp only [List.length_nil,Nat.add_zero] at size
    subst i
    have valid : Valid x ⟨.forward,ps,x.peers.length,j,total⟩ :=
      ⟨perm,by dsimp;omega,right,Nat.le_refl _,left⟩
    by_cases met : x.quota ≤ total
    · exact ⟨0,Nat.zero_le _,.enough valid met⟩
    · exact ⟨0,Nat.zero_le _,.exhausted valid (by omega)⟩
  | cons point ys ih =>
    intro xs ps i j total perm back front unseen later left right size account
    obtain ⟨k,b⟩ := point
    obtain ⟨eq,rest⟩ := forward_head front
    subst k
    simp only [List.length_cons] at size ⊢
    have valid : Valid x ⟨.forward,ps,i,j,total⟩ := ⟨perm,by dsimp;omega,right,by dsimp;omega,left⟩
    by_cases met : x.quota ≤ total
    · rw [scanPlan,if_pos (Nat.sub_eq_zero_of_le met)]
      exact ⟨0,Nat.zero_le _,.enough valid met⟩
    have known := unvisited_first later
    have pending := unvisited_tail later
    have need : total < x.quota := by omega
    rw [scanPlan,if_neg (by omega : x.quota-total ≠ 0)]
    cases b with
    | false =>
      obtain ⟨n,bound,walk⟩ := ih xs ps (i+1) j total perm back rest unseen pending left (by omega)
        (by omega) account
      exact ⟨n+1,by omega,.skip valid need (by omega) known walk⟩
    | true =>
      obtain ⟨n,bound,walk⟩ := reverseScan ih xs ps i j total perm back rest unseen pending
        left right (by omega) account need
      refine ⟨n+1,by omega,.candidate valid need (by omega) known ?_⟩
      unfold searchResult at walk
      cases h : nextInbound xs <;> simp only [h,if_true,List.foldl_nil,List.foldl_cons] at walk ⊢ <;>
        exact walk

end Libp2p.KeepOutbound
