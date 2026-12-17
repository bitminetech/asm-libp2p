import Requirements.CtlIdontwant
import Proofs.FieldBytesReference

namespace Libp2p.CtlIdontwant
open PbNext

variable {q : Request} {n : Nat}

theorem noBudget (fuel : Nat) : ids q fuel n 0 = [] := by cases fuel <;> simp [ids]

theorem search (v : Valid q) (fuel : Nat) {f : Stage} (start : FieldBytes.Entry (decoder q) f)
    (fits : Fits q n) (enough : q.input.length - n < fuel) {left : Word} (nz : left ≠ 0) (head : Word) :
    ∃ xs, Search q n f left head xs (ids q fuel n left) ∧ xs.length ≤ fuel := by
  induction fuel generalizing f n left head with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨ls,j,path,bound⟩ := FieldBytes.readPathAt (q:=decoder q) v fits start
    rw [ids,if_neg nz]
    dsimp only
    by_cases ok : (readField q n).found = 1
    · rw [if_pos ok]
      have ⟨gt,le,sz⟩ := FieldBytes.advance (q:=decoder q) v fits ok
      change n < (readField q n).next.toNat at gt
      change (readField q n).next.toNat ≤ q.input.length at le
      have rest := fun (left : Word) => ih (left:=left) (f:=.scan 0 0 0) (n:=(readField q n).next.toNat) (.inl rfl) le (by omega)
      by_cases hit : (readField q n).key = 10
      · rw [if_pos hit]
        have slice : Slice q (readField q n) := by
          unfold Slice readField
          rw [(sz (by change (readField q n).key &&& 7 = 2; rw [hit]; decide)).2]
          exact le
        by_cases stop : left-1 = 0
        · rw [stop,noBudget]
          exact ⟨_,.last path bound ok hit slice stop,by simp⟩
        obtain ⟨xs,r,cost⟩ := rest _ stop (nextHead q head (readField q n))
        exact ⟨_,.more path bound ok hit slice stop le r,by simp;omega⟩
      rw [if_neg hit]
      obtain ⟨xs,r,cost⟩ := rest _ nz head
      exact ⟨_,.skip path bound ok hit le r,by simp;omega⟩
    rw [if_neg ok]
    exact ⟨_,.done path bound ok,by simp⟩

theorem schedule (v : Valid q) : ∃ xs, Schedule q xs := by
  unfold Schedule
  by_cases active : heard q ∧ q.budget ≠ 0
  · simp only [if_pos active]
    by_cases z : q.input.length = 0
    · have nil := List.length_eq_zero_iff.mp z
      have ref : selected q = [] := by
        unfold selected
        rw [z,ids,if_neg active.2,readField,FieldBytes.readField,decoder]
        simp only [nil]
        rfl
      have p : Path q.toRequest 0 .initial [⟨.noInput,0⟩] 0 (.report empty) :=
        .next (.noInput z) .stop
      rw [ref]
      exact ⟨_,.done p (by decide) (by decide),by simp⟩
    exact search (q:=q) (n:=0) v (q.input.length+1) (.inr ⟨rfl,z⟩) (Nat.zero_le _) (by omega) active.2 q.head
  exact ⟨[],by rw [if_neg active]⟩

theorem usable_iff (o : Response) : usable o ↔ o.length-1 < 32 := by
  unfold usable
  generalize o.length = x
  bv_omega

end Libp2p.CtlIdontwant
