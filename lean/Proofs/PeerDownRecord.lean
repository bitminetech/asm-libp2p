import Proofs.PeerDownLayout
import Proofs.ShellEventReference

namespace Libp2p.PeerDown

open ShellEvent (Fits Valid Target newCount bounded appendRecord fill dest displacement)

variable {a : Args} {x : Word}

theorem targetWithin (ok : Valid a.q.action) (room : Fits a.q.action)
    (loc : Target a.actions a.q.action x) : ∀ b, covers x 8 b → a.actionBytes b := by
  obtain ⟨i,hi,rfl⟩ := bounded ok room loc
  change i+8 ≤ a.q.extent at hi
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨i+j,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem countApart (g : Geometry a) (room : Fits a.q.action) {k : Nat} (hk : k+8 ≤ 80) :
    disjoint (a.actions+16) 8 (a.record+word k) 8 := by
  have fits := g.action.sizeFits
  change a.q.extent < 2^64 at fits
  change 80 ≤ a.q.extent - (24+a.q.written) at room
  rintro b ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  change a.actions+word 16+word i = a.actions+word (24+a.q.written)+word k+word j at eq
  simp only [BitVec.add_assoc,word,← BitVec.ofNat_add] at eq
  have cancel : ∀ x y z : Word, x+y=x+z → y=z := by intros;bv_omega
  have e := congrArg BitVec.toNat (cancel _ _ _ eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem recordCursor (a : Args) (room : Fits a.q.action) :
    a.actions + word (newCount a.q.action) - 56 = a.record := by
  rw [newCount, if_pos room]
  change a.actions + word (a.q.written + 80) - 56 = a.actions + word (24+a.q.written)
  simp only [word,BitVec.ofNat_add]
  bv_omega

theorem oldHandle (g : Geometry a) :
    ((1#32 ++ a.q.generation) <<< 32) + a.q.departure.peer = handle a.q := by
  have bound := g.index
  unfold handle Handle.pack
  have append (x y : BitVec 32) :
      (x ++ y).toNat = x.toNat * 2^32 + y.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,append,append]
  have := a.q.generation.isLt
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  omega

theorem appendCount {M : Type} {put : M → Word → Word → M} {read : M → View}
    (m : M) (g : Geometry a) (room : Fits a.q.action)
    (same : ∀ n v, read (put n (a.actions+16) v) (a.actions+16) = v)
    (away : ∀ n x v, Target a.actions a.q.action x → disjoint (a.actions+16) 8 x 8 →
        read (put n x v) (a.actions+16) = read n (a.actions+16)) :
    read (appendRecord put a.actions a.q.action m) (a.actions+16) = word (newCount a.q.action) := by
  have keep (i k : Nat) (n : M) (left : i+k = a.q.action.words) :
      read (fill put a.record i n k) (a.actions+16) = read n (a.actions+16) := by
    induction k generalizing i n with
    | zero => rfl
    | succ k ih =>
      rw [fill,ih _ _ (by omega)]
      apply away _ _ _ (.body _ (by omega))
      change i+(k+1) = 8 at left
      exact countApart g room (k:=16+i*8) (by omega)
  have size : ∀ n v, read (put n a.record v) (a.actions+16) = read n (a.actions+16) :=
    fun n v => away n a.record v .size (by simpa [word] using countApart g room (k:=0) (by decide))
  have kind : ∀ n v, read (put n (a.record+8) v) (a.actions+16) = read n (a.actions+16) :=
    fun n v => away n _ v .kind (countApart g room (k:=8) (by decide))
  rw [appendRecord,if_pos room]
  change read (fill put a.record 0 (put (put (put m (a.actions+16) _) a.record _) (a.record+8) _) _) _ = _
  rw [keep _ _ _ (Nat.zero_add _), kind, size, same]

end Libp2p.PeerDown
