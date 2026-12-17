import Requirements.CtlExtensions
import Proofs.FieldBytesReference

namespace Libp2p.CtlExtensions
open PbNext

variable {q : Request} {n : Nat}

theorem search (v : Valid q) (fuel : Nat) {f : Stage} (start : FieldBytes.Entry (decoder q) f)
    (fits : Fits q n) (enough : q.input.length - n < fuel) (prev : Word) :
    ∃ xs, Search q n f prev xs (lastPartial q fuel n prev) ∧ xs.length ≤ fuel := by
  induction fuel generalizing f n prev with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨ls,j,path,bound⟩ := FieldBytes.readPathAt (q:=decoder q) v fits start
    rw [lastPartial]
    by_cases ok : (readField q n).found = 1
    · rw [if_pos ok]
      have ⟨gt,le,_⟩ := FieldBytes.advance (q:=decoder q) v fits ok
      change n < (readField q n).next.toNat at gt
      change (readField q n).next.toNat ≤ q.input.length at le
      have sel : ∃ d, Selection (readField q n) prev d
          (some (if (readField q n).key = 80 then (readField q n).value else prev)) := by
        split
        · exact ⟨_,.remember ok (by assumption)⟩
        exact ⟨_,.skip ok (by assumption)⟩
      obtain ⟨d,sel⟩ := sel
      obtain ⟨xs,rest,cost⟩ := ih (f:=.scan 0 0 0) (n:=(readField q n).next.toNat)
        (.inl rfl) le (by omega) (if (readField q n).key = 80 then (readField q n).value else prev)
      exact ⟨_,.more path bound sel le rest,by simp;omega⟩
    rw [if_neg ok]
    exact ⟨_,.done path bound (.absent ok),by simp⟩

theorem schedule (v : Valid q) : ∃ xs, Schedule q xs := by
  by_cases z : q.input.length = 0
  · have nil := List.length_eq_zero_iff.mp z
    have ref : lastValue q = 0 := by
      unfold lastValue
      rw [z,lastPartial,readField,FieldBytes.readField,decoder]
      simp only [nil]
      rfl
    have p : Path q.toRequest 0 .initial [⟨.noInput,0⟩] 0 (.report empty) :=
      .next (.noInput z) .stop
    unfold Schedule
    rw [ref]
    exact ⟨_,.done p (by decide) (.absent (by decide)),by simp⟩
  exact search (q:=q) (n:=0) v (q.input.length+1) (.inr ⟨rfl,z⟩) (Nat.zero_le _) (by omega) 0

end Libp2p.CtlExtensions
