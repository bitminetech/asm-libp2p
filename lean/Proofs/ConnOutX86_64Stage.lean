import Proofs.PeerEvictX86_64Memory
import Proofs.ConnOutReference
import Requirements.MsPutX86_64Equal

namespace Libp2p.ConnOut.X86_64
open X86
open IdxFind.X86_64 (patchOutside)

theorem laws (p : Val) : StageLaws Mem.write MsPut.X86_64.store Mem.read (fun m => m.readSize .q) p := by
  constructor
  · intro m i j v hi hj
    by_cases h : j = i
    · subst j; simp [Mem.read,Mem.write]
    rw [if_neg h]
    exact Mem.read_write_ne _ _ _ _ (fun eq => h ((addr_inj (p := p) (i := j) (j := i)
      (by omega) (by omega)).mp eq))
  · exact fun m v => readSize_writeSize_q _ _ _
  · intro m j v lo hi
    apply patchOutside
    rintro ⟨i,hi',eq⟩
    have := (addr_inj (p := p) (i := j) (j := i) (by omega) (by omega)).mp eq
    omega
  · intro m i v lo hi
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    apply Mem.read_write_ne
    intro eq
    have := (addr_inj (p := p) (i := j) (j := i) (by omega) (by omega)).mp eq
    omega

end Libp2p.ConnOut.X86_64
