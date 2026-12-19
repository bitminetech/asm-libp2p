import Proofs.OnUnsubscribeHistory

namespace Libp2p.OnUnsubscribe

theorem departures_succ {M : Type} (send : Nat → PruneTo.Request → M → M)
    (remove : Nat → MeshRemove.Request → M → M) (q : Request) (n j : Nat) (m : M) :
    departures send remove q (n+1) j m =
      let cur := departures send remove q n j m
      let x := q.row (j+n)
      if joined x then remove (j+n) x.leave (send (j+n) x.prune cur) else cur := by
  induction n generalizing j m with
  | zero => simp only [departures,Nat.add_zero]
  | succ n ih =>
    rw [departures]
    rw [ih]
    simp only [departures, Nat.add_assoc, Nat.add_comm 1 n]

theorem peerMore {a : Args} (g : Geometry a) {j : Nat} (h : j < a.q.peers) :
    word (a.q.peers - j) ≠ 0#64 :=
  wordNe (j:=0) (by have := g.peers;omega) (by decide) (by omega)

theorem peerNext (q : Request) {j : Nat} (h : j < q.peers) :
    word (q.peers - j) - 1 = word (q.peers - (j+1)) := by
  have eq : q.peers - j = q.peers - (j+1) + 1 := by omega
  rw [eq,word,BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

end Libp2p.OnUnsubscribe
