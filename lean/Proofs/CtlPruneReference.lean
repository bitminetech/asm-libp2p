import Requirements.CtlPrune
import Proofs.FieldBytesReference

namespace Libp2p.CtlPrune

variable {a : Args} {q : Request} {n i : Nat} {f : Fields}
set_option maxHeartbeats 750000

theorem validNext (h : PbNext.Valid q.toRequest) (pos : n ≤ q.input.length) :
    PbNext.Valid (next q n) := by
  have count : q.offset + q.input.length < 2^64 := h.count
  constructor
  · exact Nat.mod_lt _ (by decide)
  · simp only [next,List.length_drop]
    have := Nat.mod_le (q.offset+n) 8
    omega

theorem advance {r : PbNext.Request} (v : PbNext.Valid r) (ok : (PbNext.reference r).found = 1) :
    0 < (PbNext.reference r).next.toNat ∧ (PbNext.reference r).next.toNat ≤ r.input.length ∧
    ((PbNext.reference r).key &&& 7 = 2 →
      0 < (PbNext.reference r).value.toNat ∧
      (PbNext.reference r).value.toNat + (PbNext.reference r).length.toNat =
        (PbNext.reference r).next.toNat) := by
  have nonempty : r.input ≠ [] := by
    intro eq
    simp [PbNext.reference,eq,PbNext.empty] at ok
  have eq : PbNext.reference r = FieldBytes.readField ⟨r,0⟩ 0 := by
    simp only [PbNext.reference,nonempty,if_false,FieldBytes.readField,List.drop_zero,Nat.zero_add]
    cases VarintGet.reference r.input <;> rfl
  rw [eq] at ok ⊢
  exact FieldBytes.advance (q := ⟨r,0⟩) v (Nat.zero_le _) ok

def Safe (q : Request) (f : Fields) :=
  f.size.toNat ≤ 256 → f.start + f.size.toNat ≤ q.input.length

theorem initialSafe (q : Request) : Safe q (initial q) := by
  intro small
  exact False.elim ((by decide : ¬(-1#64).toNat ≤ 256) small)

theorem cursorStep (v : PbNext.Valid q.toRequest) (pos : n ≤ q.input.length)
    (safe : Safe q f) (ok : (PbNext.reference (next q n)).found = 1) :
    let r := PbNext.reference (next q n)
    n < n+r.next.toNat ∧ n+r.next.toNat ≤ q.input.length ∧ Safe q (accept f n r) := by
  obtain ⟨lt,le,bytes⟩ := advance (validNext v pos) ok
  have length : (next q n).input.length = q.input.length - n := List.length_drop
  rw [length] at le
  refine ⟨by omega,by omega,?_⟩
  unfold accept
  split
  · split
    · rename_i wire
      have := (bytes wire).2
      intro _
      dsimp
      omega
    · exact safe
  · split
    · split <;> exact safe
    · exact safe

theorem parseSafe (v : PbNext.Valid q.toRequest) (pos : n ≤ q.input.length)
    (safe : Safe q f) (fuel : Nat) : Safe q (parse q fuel n f) := by
  induction fuel generalizing n f with
  | zero => exact safe
  | succ fuel ih =>
    rw [parse]
    split
    · rename_i ok
      obtain ⟨_,limit,update⟩ := cursorStep v pos safe ok
      exact ih limit update
    · exact safe

theorem nameLength (v : PbNext.Valid q.toRequest) (ok : usable q) :
    (name q).length = (fields q).size.toNat := by
  have bound : Safe q (fields q) := parseSafe v (Nat.zero_le _) (initialSafe _) _
  have := bound ok
  rw [name,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]

theorem foundIndex (q : Request) {k : Nat} (found : lookup q n i = some k) :
    i ≤ k ∧ k < i+n ∧ hit q k := by
  induction n generalizing i with
  | zero => cases found
  | succ n ih =>
    rw [lookup] at found
    split at found
    · rename_i yes
      cases found
      exact ⟨Nat.le_refl _,by omega,yes⟩
    · obtain ⟨lo,hi,ok⟩ := ih found
      exact ⟨by omega,by omega,ok⟩

theorem targetBound (q : Request) (found : target q = some i) : i < q.count := by
  unfold target at found
  split at found
  · simpa using (foundIndex q found).2.1
  · contradiction

end Libp2p.CtlPrune
