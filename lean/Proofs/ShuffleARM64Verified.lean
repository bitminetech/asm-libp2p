import Proofs.ShuffleARM64Finish

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem verified (e : Entry b d r f s) :
    ∃ t, Run b d r f s t ∧ t.readReg64 .x0 = 0 ∧
      Result (buffers b d r f s) s.mem t.mem (buffers b d r f s).count ∧
      RandomBelow.ARM64.ABI s t := by
  let q := buffers b d r f s
  obtain ⟨u,pre,h,pc,rem,st⟩ := startLoop e
  obtain ⟨v,rounds,inv,exit,res⟩ := h.loop e q.count pc rem (Nat.le_refl _)
  obtain ⟨t,post,mem,zero,abi⟩ := finish e inv exit
  rw [st.scratch.keyEq e.valid,st.counterEq e.valid e.valid.input] at rounds
  refine ⟨t,⟨u,v,pre,rounds,post⟩,zero,?_,abi⟩
  rw [mem]
  exact Result.before (Nat.le_refl _) e.valid st res

end Libp2p.Shuffle.ARM64
