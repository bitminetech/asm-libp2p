import Proofs.RandomBlockX86_64Equal

namespace Libp2p.RandomBelow.X86_64
open Crypto.X86_64 X86

theorem sameWord (m t : Mem) (p : Val)
    (eq : ∀ i : Fin 8, t.read (p + BitVec.ofNat 64 i.val) = m.read (p + BitVec.ofNat 64 i.val)) :
    t.readSize .q p = m.readSize .q p := by
  rw [byteView_read64,byteView_read64]
  exact RandomBlock.same64 _ eq

end Libp2p.RandomBelow.X86_64
