import Models.ShuffleX86_64Call

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64


/-- The trace contains exactly one real bounded draw and two word stores per
    nonterminal round. Each step carries the proved callee entry and safety
    witnesses and observations for the pair of positions disclosed. -/
inductive Loop (b : Word) (d r f : Relocation) (s : Cpu) :
    Nat → List Nat → Cpu → Cpu → Prop where
  | stop {n : Nat} {u v : Cpu}  :
      n ≤ 1 → Segment b d (buffers b d r f s).fixed 6 u 8 v →
      Loop b d r f s n [] u v
  | step {n p : Nat} {ps : List Nat} {t u v w z : Cpu}  :
      p < n+2 → n+2 ≤ (buffers b d r f s).count →
      Segment b d (buffers b d r f s).fixed 6 t 14 u →
      Ready b d r f s u →
      Draw b d r f u v →
      CallSafe b d r f u v →
      Segment b d ((buffers b d r f s).plan p (n+1)) 14 v 22 w →
      Loop b d r f s (n+1) ps w z →
      Loop b d r f s (n+2) (p::ps) t z

def Run (b : Word) (d r f : Relocation) (s : Cpu)  (t : Cpu)  :=
  let q := buffers b d r f s
  ∃ u v, Segment b d q.fixed 0 s 6 u ∧
    Loop b d r f s q.count (choices (q.key (byteView s.mem)) (q.counter (byteView s.mem)) q.count)
      u v ∧
    Segment b d q.fixed 22 v 25 t


end Libp2p.Shuffle.X86_64
