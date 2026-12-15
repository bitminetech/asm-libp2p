import Proofs.SeenDropTailReference

namespace Libp2p.SeenDropTail

open IdxDel (row cell Entry DataAt)

theorem transfer {q : IdxDel.Request} (v : IdxDel.Valid q)
    {r r' : Word → Word} {g g' : Word → Cell} {f f' : Word → BitVec 8} {i a t : Word}
    (data : DataAt r g f i a t q)
    {P : Word → Prop} (sep : Separate q i a t P)
    (words : ∀ x, (∀ j < 8, P (x + word j)) → r' x = r x)
    (cells : ∀ x, (∀ j < 4, P (x + word j)) → g' x = g x)
    (bytes : ∀ x, P x → f' x = f x) : DataAt r' g' f' i a t q := by
  apply data_transport v data
  · intro j hj
    apply words
    intro k hk
    simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using sep.header (j*8+k) (by omega)
  · intro j hj
    apply cells
    intro k hk
    simpa only [cell,word,BitVec.ofNat_add,BitVec.add_assoc] using sep.indexBytes (j*4+k) (by omega)
  · intro e he
    have b := (IdxDel.row_fits v he).1
    apply words
    intro k hk
    simpa only [row,word,BitVec.ofNat_add,BitVec.add_assoc] using sep.rows (e.index*q.stride+k) (by omega)
  · intro e he j hj
    have b := (IdxDel.row_fits v he).1
    apply bytes
    simpa [row,word,BitVec.ofNat_add,BitVec.add_assoc] using sep.rows (e.index*q.stride+8+j) (by omega)

end Libp2p.SeenDropTail
