import Proofs.StreamResetView

namespace Libp2p.StreamReset
set_option maxHeartbeats 1200000
variable {q : Request}

theorem flagRead {M : Type} {load : M → Word → Word} {write : M → Word → Word → M}
    {p : Word} {m : M} (l : Laws q p load write) (v : Valid q)
    (a : AtHead q p [] (load m)) :
    load (write (write m (record p q+96) (-1)) (record p q+104) 0) (record p q+24) = q.flags := by
  have g (m : M) (i : Nat) (x : Word) (al : i % 8 = 0) (hi : i ≤ 104) (ne : i ≠ 24) :=
    l.apart m _ _ x (fieldSlot v i al hi) (fieldSlot v 24 rfl (by decide)) (by omega)
  have a1 := g m 96 (-1) rfl (by decide) (by decide)
  have a2 := g (write m (record p q+96) (-1)) 104 0 rfl (by decide) (by decide)
  simp only [fieldAddr] at a1 a2
  exact a2.trans (a1.trans a.2.2.1)

end Libp2p.StreamReset
