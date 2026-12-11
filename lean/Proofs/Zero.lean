import Models.Zero

namespace Libp2p.Zero

theorem overwrite_adjacent (before : Memory) (start left right : Nat) :
    overwrite (overwrite before start left) (start + left) right =
      overwrite before start (left + right) := by
  funext address
  unfold overwrite
  split <;> split <;> (try split) <;> (first | rfl | omega)

theorem stores_reference (before : Memory) (width n start : Nat) :
    stores before width n start = overwrite before start (width * n) := by
  induction n generalizing before start with
  | zero =>
    funext address
    simp [stores, overwrite]
    omega
  | succ n ih =>
    rw [stores, ih, overwrite_adjacent, Nat.mul_succ, Nat.add_comm]

theorem trace_range (width n start address bytes : Nat)
    (issued : (address, bytes) ∈ writeTrace width n start) :
    bytes = width ∧ start ≤ address ∧ address + bytes ≤ start + width * n := by
  induction n generalizing start with
  | zero => simp [writeTrace] at issued
  | succ n ih =>
    simp only [writeTrace, List.mem_cons] at issued
    rcases issued with this | later
    · simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [Nat.mul_succ]
      omega
    · obtain ⟨rfl, lo, hi⟩ := ih (start + width) later
      rw [Nat.mul_succ]
      omega

theorem valid_iff (job : WordJob) : valid job = true ↔ Fits job.toJob := by
  unfold valid Fits WordJob.toJob
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def]
  constructor
  · rintro ⟨offset, count⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr offset)] at count
    exact ⟨offset, count⟩
  · rintro ⟨offset, count⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr offset)]
    exact ⟨offset, count⟩

theorem wordCount_bound (job : Job) : 8 * wordCount job ≤ job.count := by
  unfold wordCount
  split <;> omega

theorem mixed_stores (before : Memory) (start : Nat) (job : Job) :
    stores (stores before 8 (wordCount job) start)
      1 (job.count - 8 * wordCount job) (start + 8 * wordCount job) = overwrite before start job.count := by
  rw [stores_reference, stores_reference, Nat.one_mul, overwrite_adjacent]
  have bound := wordCount_bound job
  rw [Nat.add_sub_of_le bound]

theorem success_range {job : Job} (valid : Fits job) :
    job.offset + job.count ≤ job.extent := by
  obtain ⟨lo, hi⟩ := valid
  omega

theorem zero_count (before : Memory) (state : Nat) (job : Job)
    (empty : job.count = 0) : (reference before state job).2 = before := by
  unfold reference
  split
  · funext address
    simp [overwrite, empty]
    omega
  · rfl

end Libp2p.Zero
