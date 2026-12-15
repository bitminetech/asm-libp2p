import Proofs.PeerEvictARM64Memory
import Proofs.ConnOutReference
import Proofs.ConnOutARM64Segments

namespace Libp2p.ConnOut.ARM64
open Arm64
open PeerEvict.ARM64 (Stable readByteWrite cellByteWrite writeByteReadable readWordWrite)
open VarintLength.ARM64 (write8_allPerm write8_perm write64_outside)

theorem byteStable {m n : Memory} {P : Word → Prop} (h : Stable P m n)
    {a : Word} (ha : P a) (x : Byte) : Stable P m (n.write8 a x) := by
  refine ⟨fun p => (write8_perm _ _ _ _).trans (h.1 p),
    fun _ _ r => writeByteReadable _ _ _ (h.2.1 _ _ r),
    fun p k => by rw [← h.2.2.1]; simp only [Memory.canWrite,write8_allPerm],?_⟩
  exact fun p out => (cellByteWrite n a p x (fun e => out (e.symm ▸ ha))).trans (h.2.2.2 _ out)

theorem laws (p : Word) : StageLaws Memory.write8 Memory.write64 Memory.read8 Memory.read64 p := by
  constructor
  · intro m i j v hi hj
    simp only [readByteWrite,addr_inj (i := j) (j := i) (by omega) (by omega)]
  · exact fun m v => readWordWrite m p v
  · intro m j v lo hi
    unfold Memory.read8
    rw [write64_outside]
    intro k eq
    have := (addr_inj (p := p) (i := j) (j := k.val) (by omega) (by omega)).mp eq
    omega
  · intro m i v lo hi
    apply (byteStable (Stable.refl (fun a => a = address p i) m) rfl v).read64
    intro j hj eq
    have := (addr_inj (p := p) (i := j) (j := i) (by omega) (by omega)).mp eq
    omega

end Libp2p.ConnOut.ARM64
