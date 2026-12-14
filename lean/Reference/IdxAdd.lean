namespace Libp2p.IdxAdd

abbrev Cells := Nat → BitVec 32

structure Request where
  slots : Nat
  hash : BitVec 64
  entry : Nat

def Request.home (q : Request) := q.hash.toNat % q.slots

def Request.value (q : Request) := BitVec.ofNat 32 (q.entry + 1)

structure Valid (q : Request) (cells : Cells) : Prop where
  slotsFit : q.slots ≤ 33554432
  entryFits : q.entry < 16777216
  vacancy : ∃ i < q.slots, cells i = 0

def advance (slots i : Nat) : Nat := if i + 1 < slots then i + 1 else 0

/-- Probe in cyclic order, stopping at the first vacant slot. -/
def probe (slots : Nat) (cells : Cells) (i : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if cells i = 0 then [i] else i :: probe slots cells (advance slots i) fuel

def visits (q : Request) (cells : Cells) : List Nat := probe q.slots cells q.home q.slots

def target (q : Request) (cells : Cells) : Nat := (visits q cells).getLast?.getD q.slots

def reference (q : Request) (cells : Cells) (j : Nat) : BitVec 32 :=
  if j = target q cells then q.value else cells j

inductive Search (slots : Nat) (cells : Cells) : Nat → List Nat → Nat → Prop
  | vacant {i} (bound : i < slots) (empty : cells i = 0) : Search slots cells i [i] i
  | occupied {i rest found} (bound : i < slots) (busy : cells i ≠ 0)
      (tail : Search slots cells (advance slots i) rest found) :
      Search slots cells i (i :: rest) found

theorem Valid.positive {q : Request} {cells : Cells} (h : Valid q cells) : 0 < q.slots := by
  obtain ⟨i, hi, _⟩ := h.vacancy
  omega

theorem Valid.home_lt {q : Request} {cells : Cells} (h : Valid q cells) : q.home < q.slots :=
  Nat.mod_lt _ h.positive

theorem Valid.value_ne_zero {q : Request} {cells : Cells} (h : Valid q cells) : q.value ≠ 0 := by
  have limit := h.entryFits
  intro eq
  have v := congrArg BitVec.toNat eq
  change (q.entry + 1) % 2^32 = 0 at v
  omega

private theorem probe_success {slots : Nat} {cells : Cells} {empty i fuel : Nat}
    (start : i < slots) (stop : empty < slots) (zero : cells empty = 0)
    (enough : (if i ≤ empty then empty - i else slots - i + empty) < fuel) :
    ∃ found, Search slots cells i (probe slots cells i fuel) found := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [probe]
    by_cases here : cells i = 0
    · rw [if_pos here]
      exact ⟨_, .vacant start here⟩
    · rw [if_neg here]
      have ne : i ≠ empty := by intro eq; exact here (eq ▸ zero)
      obtain ⟨found, tail⟩ := ih (i := advance slots i)
        (by unfold advance; split <;> omega)
        (by unfold advance; split <;> split <;> split at enough <;> omega)
      exact ⟨found, .occupied start here tail⟩

theorem Search.last {slots cells i path found} (h : Search slots cells i path found) :
    path.getLast? = some found ∧ found < slots ∧ cells found = 0 := by
  induction h with
  | vacant bound empty => exact ⟨rfl, bound, empty⟩
  | occupied _ _ _ ih =>
    refine ⟨?_, ih.2⟩
    rw [List.getLast?_cons, ih.1]
    rfl

theorem Valid.search {q : Request} {cells : Cells} (h : Valid q cells) :
    Search q.slots cells q.home (visits q cells) (target q cells) := by
  obtain ⟨empty, stop, zero⟩ := h.vacancy
  obtain ⟨found, path⟩ := probe_success (fuel := q.slots) h.home_lt stop zero (by split <;> omega)
  unfold target visits
  rw [path.last.1]
  exact path

theorem probe_length (slots : Nat) (cells : Cells) (i fuel : Nat) :
    (probe slots cells i fuel).length ≤ fuel := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [probe]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

theorem visits_length (q : Request) (cells : Cells) : (visits q cells).length ≤ q.slots :=
  probe_length _ _ _ _

end Libp2p.IdxAdd
