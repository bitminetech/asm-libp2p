import Requirements.FieldBytes
import Proofs.PbNextReference

namespace Libp2p.FieldBytes
open PbNext
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {q : Request} {n : Nat}

theorem positiveWidth {xs : List UInt8} {v w : Nat}
    (h : VarintGet.reference xs = .complete v w) : 0 < w := by
  rw [← VarintGet.scan_eq_reference] at h
  cases xs with
  | nil => contradiction
  | cons x rest =>
    rw [VarintGet.scan] at h
    split at h
    · cases h; decide
    cases e : VarintGet.scan 8 rest <;> rw [e] at h <;> cases h
    omega

def Entry (q : Request) (f : Stage) :=
  f = .scan 0 0 0 ∨ f = .initial ∧ q.input.length ≠ 0

theorem readPathAt (v : Valid q) (fits : Fits q n) {f : Stage} (start : Entry q f) :
    Reaches q n f (readField q n) 23 := by
  suffices h : Reaches q n (.scan 0 0 0) (readField q n) 22 by
    rcases start with rfl|⟨rfl,more⟩
    · obtain ⟨ls,j,p,b⟩ := h
      exact ⟨ls,j,p,by omega⟩
    exact prepend (.enter more) h
  obtain ⟨ls,p,b⟩ := readPath (q:=q.toRequest) 0 n
  unfold readField
  cases e : VarintGet.reference (q.input.drop n) <;> rw [e] at p
  case complete k w =>
    have len := (lengthLimit e).2
    rw [List.length_drop] at len
    have endKey : Fits q (n+w) := by unfold Fits at *;omega
    simp [afterScan,word] at p
    exact appendPath p b (keyRead v endKey _)
  all_goals exact ⟨ls,_,p,by omega⟩

def Advances (q : Request) (n : Nat) (r : Response) :=
  r.found = 1 → n < r.next.toNat ∧ r.next.toNat ≤ q.input.length ∧
    (r.key &&& 7 = 2 → 0 < r.value.toNat ∧ r.value.toNat + r.length.toNat = r.next.toNat)

theorem advanceScalar {p : Nat} (v : Valid q) (lt : n < p) (fit : p ≤ q.input.length)
    {k : Word} (kind : k &&& 7 ≠ 2) (a : Word) :
    Advances q n (scalarResult k a p) := by
  have := v.count
  simp [Advances,scalarResult,word,Nat.mod_eq_of_lt (show p < 2^64 by omega),lt,fit]
  intro h
  exact False.elim (kind h)

theorem advanceFixed {p size : Nat} (v : Valid q) (lt : n < p) (fit : p ≤ q.input.length)
    {k : Word} (kind : k &&& 7 ≠ 2) :
    Advances q n (fixed k p size (q.input.drop p)) := by
  simp only [fixed,EthLib.Networking.Encoding.ByteReader.bytes]
  by_cases enough : ((q.input.drop p).take size).length = size
  · rw [if_pos enough]
    rw [List.length_take,List.length_drop] at enough
    exact advanceScalar (p:=p+size) v (by omega) (by omega) kind _
  · rw [if_neg enough]
    simp [Advances,invalid]

theorem advancePayload {p : Nat} (v : Valid q) (lt : n < p) (fit : p ≤ q.input.length)
    (k : Word) : Advances q n (payload k p (q.input.drop p)) := by
  unfold payload
  cases e : VarintGet.reference (q.input.drop p) <;> simp only
  case complete x width =>
    have len := (lengthLimit e).2
    rw [List.length_drop] at len
    split
    · rename_i h
      exact advanceScalar v (by omega) (by omega) (k:=k) (by rw [h];decide) _
    rw [List.length_drop]
    split
    · have := v.count
      have bound : p+width+x ≤ q.input.length := by omega
      simp [Advances,word,Nat.mod_eq_of_lt (show p+width+x < 2^64 by omega),
        Nat.mod_eq_of_lt (show p+width < 2^64 by omega),Nat.mod_eq_of_lt (show x < 2^64 by omega)]
      omega
    · simp [Advances,invalid]
  all_goals simp [Advances,invalid]

theorem advance (v : Valid q) (fits : Fits q n) : Advances q n (readField q n) := by
  unfold readField
  cases e : VarintGet.reference (q.input.drop n)
  case complete key w =>
    have len := (lengthLimit e).2
    have pos := positiveWidth e
    rw [List.length_drop] at len
    unfold Fits at fits
    have bound : n+w ≤ q.input.length := by omega
    simp only [field]
    split
    · simp [Advances,invalid]
    split
    · exact advancePayload v (by omega) bound _
    split
    · rename_i h
      exact advanceFixed v (by omega) bound (by rw [h];decide)
    split
    · rename_i h
      exact advanceFixed v (by omega) bound (by rw [h];decide)
    simp [Advances,invalid]
  all_goals simp [Advances,invalid]


def InBounds (q : Request) (v : Slice) :=
  v.start.toNat + v.length.toNat ≤ q.input.length ∧ (v.start = 0 → v.length = 0)

theorem search (v : Valid q) (fuel : Nat) {f : Stage} (start : Entry q f)
    (fits : Fits q n) (enough : q.input.length - n < fuel) :
    InBounds q (seek q fuel n) ∧ ∃ xs, Search q n f xs (seek q fuel n) ∧ xs.length ≤ fuel := by
  induction fuel generalizing n f with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨ls,j,path,bound⟩ := readPathAt v fits start
    rw [seek]
    by_cases ok : (readField q n).found = 1
    · rw [if_pos ok]
      have ⟨gt,le,span⟩ := advance v fits ok
      by_cases hit : (readField q n).key &&& 7 = 2 ∧ (readField q n).key >>> 3 = q.wanted
      · rw [if_pos hit]
        obtain ⟨positive,exactEnd⟩ := span hit.1
        refine ⟨⟨by change (readField q n).value.toNat + (readField q n).length.toNat ≤ _;omega,?_⟩,
          _,.done path bound (.hit ok hit.1 hit.2),by simp⟩
        intro zero
        change (readField q n).value = 0 at zero
        rw [zero] at positive
        contradiction
      rw [if_neg hit]
      have sel : ∃ d, Selection q (readField q n) d none := by
        by_cases bytes : (readField q n).key &&& 7 = 2
        · exact ⟨_,.skipBytes ok bytes (fun eq => hit ⟨bytes,eq⟩)⟩
        exact ⟨_,.skipScalar ok bytes⟩
      obtain ⟨d,sel⟩ := sel
      obtain ⟨valid,xs,rest,cost⟩ := ih (f:=.scan 0 0 0) (n:=(readField q n).next.toNat)
        (.inl rfl) le (by omega)
      exact ⟨valid,_,.more path bound sel le rest,by simp;omega⟩
    rw [if_neg ok]
    exact ⟨by simp [InBounds,noneFound],_,.done path bound (.absent ok),by simp⟩

theorem schedule (v : Valid q) : ResultValid q ∧ ∃ xs, Schedule q xs := by
  by_cases z : q.input.length = 0
  · have nil := List.length_eq_zero_iff.mp z
    have ref : reference q = noneFound := by
      unfold reference
      rw [z,seek,readField,nil]
      rfl
    have p : Path q.toRequest 0 .initial [⟨.noInput,0⟩] 0 (.report empty) :=
      .next (.noInput z) .stop
    unfold ResultValid Schedule
    rw [ref]
    exact ⟨by simp [noneFound],_,.done p (by decide) (.absent (by decide)),by simp⟩
  exact search (q:=q) (n:=0) v (q.input.length+1) (.inr ⟨rfl,z⟩) (Nat.zero_le _) (by omega)

end Libp2p.FieldBytes
