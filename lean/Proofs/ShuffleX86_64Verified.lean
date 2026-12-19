import Proofs.ShuffleX86_64Finish
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem verified (e : Entry b d r f s) :
    ∃ t, Run b d r f s t ∧ t.regs.rax = 0 ∧
      Result (buffers b d r f s) (byteView s.mem) (byteView t.mem) (buffers b d r f s).count ∧
      RandomBelow.X86_64.ABI s t := by
  let q := buffers b d r f s
  obtain ⟨u,pre,h,pc,rem,st⟩ := startLoop e
  obtain ⟨v,rounds,inv,exit,res⟩ := h.loop e q.count pc rem (Nat.le_refl _)
  obtain ⟨t,post,mem,zero,abi⟩ := finish e inv exit
  rw [st.scratch.keyEq e.valid,st.counterEq e.valid e.valid.input] at rounds
  refine ⟨t,⟨u,v,pre,rounds,post⟩,zero,?_,abi⟩
  rw [mem]
  exact Result.before (Nat.le_refl _) e.valid st res

end Libp2p.Shuffle.X86_64
