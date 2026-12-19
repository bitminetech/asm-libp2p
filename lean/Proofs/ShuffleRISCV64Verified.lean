import Proofs.ShuffleRISCV64Finish

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}

theorem verified (e : Entry b d r f s m) :
    ∃ t a, Run b d r f s m t a ∧ t.reg 10 = 0 ∧
      Result (buffers b d r f s) s.mem t.mem (buffers b d r f s).count ∧
      RandomBelow.RISCV64.ABI s t m a := by
  let q := buffers b d r f s
  obtain ⟨u,j,pre,h,pc,rem,st⟩ := startLoop e
  obtain ⟨v,k,rounds,inv,exit,res⟩ := h.loop e q.count pc rem (Nat.le_refl _)
  obtain ⟨t,a,post,mem,zero,abi⟩ := finish e inv exit
  rw [st.scratch.keyEq e.valid,st.counterEq e.valid e.valid.input] at rounds
  refine ⟨t,a,⟨u,j,v,k,pre,rounds,post⟩,zero,?_,abi⟩
  rw [mem]
  exact Result.before (Nat.le_refl _) e.valid st res

end Libp2p.Shuffle.RISCV64
