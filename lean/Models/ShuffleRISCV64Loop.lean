import Models.ShuffleRISCV64Call

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort


/-- The trace contains exactly one real bounded draw and two word stores per
    nonterminal round. Each step carries the proved callee entry and safety
    witnesses and observations for the pair of positions disclosed. -/
inductive Loop (b : Word) (d r f : Relocation) (s : CPU) :
    Nat → List Nat → CPU → Machine → CPU → Machine → Prop where
  | stop {n : Nat} {u v : CPU} {a c : Machine} :
      n ≤ 1 → Segment b d (buffers b d r f s).fixed 8 u a 10 v c →
      Loop b d r f s n [] u a v c
  | step {n p : Nat} {ps : List Nat} {t u v w z : CPU} {m a c l j : Machine} :
      p < n+2 → n+2 ≤ (buffers b d r f s).count →
      Segment b d (buffers b d r f s).fixed 8 t m 16 u a →
      Ready b d r f s u →
      Draw b d r f u a v c →
      CallSafe b d r f u a v c →
      Segment b d ((buffers b d r f s).plan p (n+1)) 16 v c 28 w l →
      Loop b d r f s (n+1) ps w l z j →
      Loop b d r f s (n+2) (p::ps) t m z j

def Run (b : Word) (d r f : Relocation) (s : CPU) (m : Machine) (t : CPU) (n : Machine) :=
  let q := buffers b d r f s
  ∃ u a v c, Segment b d q.fixed 0 s m 8 u a ∧
    Loop b d r f s q.count (choices (q.key s.mem) (q.counter s.mem) q.count)
      u a v c ∧
    Segment b d q.fixed 28 v c 32 t n


end Libp2p.Shuffle.RISCV64
