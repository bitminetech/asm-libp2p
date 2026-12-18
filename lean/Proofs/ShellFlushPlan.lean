import Models.ShellFlushPlan

namespace Libp2p.ShellFlush
open ShellConnEvent

theorem pump_plan {send : Service} {again used : Nat} (legal : Permitted again used send)
    (fuel sent : Nat) (le : sent ≤ used) (enough : used - sent ≤ fuel) :
    Drain again used sent (attempts send used fuel sent) (pump send used fuel sent) := by
  induction fuel generalizing sent with
  | zero => exact .full (by omega)
  | succ fuel ih =>
    rw [attempts, pump]
    split
    · exact .full ‹_›
    have more : sent < used := by omega
    have ok := legal sent more
    cases h : send sent with
    | blocked => exact .stop more (.inr rfl)
    | failed e =>
      rw [h] at ok
      exact .error more ok
    | accepted n =>
      rw [h] at ok
      change n ≤ used - sent at ok
      cases n with
      | zero => exact .stop more (.inl rfl)
      | succ n => exact .progress ok (ih _ (by omega) (by omega))

theorem Drain.account {again used sent : Nat} {calls : List Attempt} {r : Result}
    (h : Drain again used sent calls r) :
    r.status = 0 ∧ sent ≤ r.sent ∧ r.sent ≤ used ∧
    r.sent = sent + (calls.map credited).sum ∧ calls.length ≤ used-sent ∧
    (r.error = 0 ∨ (r.sent < used ∧ r.error < 2^32 ∧ r.error ≠ again)) := by
  induction h with
  | full eq => simp [eq]
  | stop more retry =>
    rcases retry with rfl | rfl <;> simp [credited] <;> omega
  | error more valid => simp [credited] <;> omega
  | progress size _ ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons, credited]
    exact ⟨ih.1, by omega, by omega, by omega, by omega, ih.2.2.2.2.2⟩

theorem reserved {q : Request} (valid : Valid q) (space : 64 ≤ q.room) (sent e : Nat) :
    Valid (sentEvent q sent) ∧ Fits (sentEvent q sent) ∧
    Valid (closedEvent q sent e) ∧ Fits (closedEvent q sent e) := by
  rcases valid with ⟨a,b,c,d,f⟩
  simp only [Fits, Request.length, Request.room, Request.cursor, sentEvent, closedEvent] at *
  refine ⟨⟨a,b,c,d,f⟩,by omega,⟨a,b,?_,?_,f⟩,?_⟩ <;> split <;> (try simp only [Request.cursor]) <;> omega

theorem accounting {q : Request} {used again : Nat} {send : Service}
    (valid : Valid q) (legal : Permitted again used send) :
    let r := reference q used send
    let sends := plan q used send
    r.sent = (sends.map credited).sum ∧ r.sent ≤ used ∧ sends.length ≤ used ∧
    (r.status ≠ 0 → r.sent = 0 ∧ r.error = 0) ∧
    (∀ ev ∈ completions q r, Valid ev ∧ Fits ev) := by
  by_cases empty : used = 0
  · simp [reference,plan,empty,completions]
  by_cases short : q.room < 64
  · simp [reference,plan,empty,short,completions]
  simp only [reference,plan,empty,short,or_self,if_false]
  have h := (pump_plan legal used 0 (Nat.zero_le _) (by omega)).account
  generalize pump send used used 0 = r at h ⊢
  obtain ⟨a,b,c,d⟩ := reserved valid (by omega) r.sent r.error
  refine ⟨by omega,by omega,by omega,fun no => False.elim (no h.1),?_⟩
  intro ev mem
  simp only [completions,List.mem_append] at mem
  rcases mem with hmem | hmem
  · split at hmem
    · contradiction
    obtain rfl := List.mem_singleton.mp hmem
    exact ⟨a,b⟩
  · split at hmem
    · contradiction
    obtain rfl := List.mem_singleton.mp hmem
    exact ⟨c,d⟩

theorem rollback {M : Type} (put : M → Word → Word → M) (compact : M → Nat → M)
    (entry events : Word) (q : Request) (used : Nat) (send : Service)
    (m : M) (lease : ShellDrop.Lease) (someData : used ≠ 0) (short : q.room < 64) :
    reference q used send = ⟨1,0,0⟩ ∧ plan q used send = [] ∧
    finish put compact entry events q used (reference q used send) m = m ∧
    completions q (reference q used send) = [] ∧ released lease (reference q used send) = [] := by
  simp [reference, plan, someData, short, finish, completions, released]

end Libp2p.ShellFlush
