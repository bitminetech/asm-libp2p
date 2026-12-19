import Models.ShuffleARM64Call

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported


/-- The trace contains exactly one real bounded draw and two word stores per
    nonterminal round. Each step carries the proved callee entry and safety
    witnesses and observations for the pair of positions disclosed. -/
inductive Loop (b : Word) (d r f : Relocation) (s : State) :
    Nat → List Nat → State → State → Prop where
  | stop {n : Nat} {u v : State}  :
      n ≤ 1 → Segment b d (buffers b d r f s).fixed 8 u 10 v →
      Loop b d r f s n [] u v
  | step {n p : Nat} {ps : List Nat} {t u v w z : State}  :
      p < n+2 → n+2 ≤ (buffers b d r f s).count →
      Segment b d (buffers b d r f s).fixed 8 t 16 u →
      Ready b d r f s u →
      Draw b d r f u v →
      CallSafe b d r f u v →
      Segment b d ((buffers b d r f s).plan p (n+1)) 16 v 24 w →
      Loop b d r f s (n+1) ps w z →
      Loop b d r f s (n+2) (p::ps) t z

def Run (b : Word) (d r f : Relocation) (s : State)  (t : State)  :=
  let q := buffers b d r f s
  ∃ u v, Segment b d q.fixed 0 s 8 u ∧
    Loop b d r f s q.count (choices (q.key s.mem) (q.counter s.mem) q.count)
      u v ∧
    Segment b d q.fixed 24 v 28 t


end Libp2p.Shuffle.ARM64
