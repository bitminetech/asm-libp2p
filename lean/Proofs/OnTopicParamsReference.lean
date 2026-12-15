import Requirements.OnTopicParams
import Proofs.TopicFindReference

namespace Libp2p.OnTopicParams

theorem free_eq (i : Nat) (rows : List Entry) :
    free i rows = (rows.findIdx? (fun e => !e.used)).map (i + ·) := by
  induction rows generalizing i with
  | nil => simp [free]
  | cons e es ih =>
    cases h : e.used
    · simp [free,h,List.findIdx?_cons]
    · simp [free,h,List.findIdx?_cons,ih,Option.map_map,Function.comp_def,Nat.add_assoc,
        Nat.add_comm 1]

theorem free_bound {i j : Nat} {rows : List Entry} (h : free i rows = some j) :
    j < i + rows.length := by
  induction rows generalizing i with
  | nil => simp [free] at h
  | cons e es ih =>
    simp only [free] at h
    simp only [List.length_cons]
    split at h
    · have := ih h
      omega
    · cases h
      omega

theorem outcome {q : Request} (v : TopicFind.Valid q.toRequest) : Outcome q := by
  refine ⟨TopicFind.outcome q.toRequest,?_,?_⟩
  · simp [slot,free_eq]
  · intro i h
    unfold slot at h
    split at h
    · have := free_bound h
      have := v.table
      omega
    · contradiction

theorem rewind (p : Word) (q : Request) :
    record p q q.entries.length - word q.entries.length * 456 = record p q 0 := by
  simp [record,TopicFind.record,word,BitVec.ofNat_add,BitVec.ofNat_mul,← BitVec.add_assoc]
  bv_omega

theorem displacement_next (i : Nat) :
    displacement i + 8 = displacement (i+1) := by
  simp [displacement,word,Nat.add_mul,BitVec.ofNat_add]

theorem copy_end {i : Nat} (hi : i ≤ 55) :
    displacement i = 440 ↔ i = 55 := by
  change word (i*8) = word 440 ↔ _
  rw [TopicFind.eq_word (by omega) (by decide)]
  omega

end Libp2p.OnTopicParams
