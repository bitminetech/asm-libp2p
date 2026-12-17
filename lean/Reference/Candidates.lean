import Reference.GsReady
import Reference.SortScore

namespace Libp2p.Candidates

abbrev Word := BitVec 64
abbrev Index := BitVec 32
abbrev word := BitVec.ofNat 64

structure Row where
  state : Index
  flags : Word
  stream : Word
  score : Word
  membership : Word
  backoff : Word

structure Request where
  count : Nat
  stride : Nat
  need : Word
  refuse : Word
  floor : Word
  now : Word
  rows : Nat → Row

/-- Reject only an ordered score strictly below the requested floor. -/
def sufficient (x floor : Word) : Prop :=
  ¬(SortScore.ordered x ∧ SortScore.ordered floor ∧ SortScore.rank x < SortScore.rank floor)

instance (x floor : Word) : Decidable (sufficient x floor) := by
  unfold sufficient
  infer_instance

def accepts (q : Request) (r : Row) : Prop :=
  GsReady.reference r.state r.flags r.stream = 1 ∧
  (q.need &&& 512 = 0 ∨ r.flags &&& 1 ≠ 0) ∧
  (r.membership &&& ((q.need ||| 1) &&& 255)) = ((q.need ||| 1) &&& 255) ∧
  r.membership &&& (q.refuse &&& 255) = 0 ∧
  (q.refuse &&& 256 = 0 ∨ r.backoff ≤ q.now) ∧
  sufficient r.score q.floor

instance (q : Request) (r : Row) : Decidable (accepts q r) := by
  unfold accepts
  infer_instance

def selected (q : Request) (n : Nat) :=
  ((List.range n).filter (fun i => decide (accepts q (q.rows i)))).map (BitVec.ofNat 32)

def reference (q : Request) := selected q q.count

end Libp2p.Candidates
