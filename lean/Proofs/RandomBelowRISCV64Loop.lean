import Proofs.RandomBelowRISCV64Round

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

variable {b x n : Word} {d : Relocation} {q : Layout} {s t : CPU} {k p : Nat}

theorem repeatRounds (h : Inv b x n s t k) (count : k ≤ 64) (pos : 0 < n.toNat)
    {m a : Machine} (code : Text b d s) (board : ScalarBoard a) (view : StateAgrees a t)
    (pre : Rounds b d q s m p t a) :
    ∃ v c, Rounds b d q s m (p+k) v c ∧ Inv b x n s v 0 ∧
      SystemRegistersAgree a c ∧ StateAgrees c v := by
  induction k generalizing p t a with
  | zero => exact ⟨t,a,pre,h,fun _ _ => rfl,view⟩
  | succ k ih =>
    obtain ⟨u,g,step,inv⟩ := oneRound (q := q) h count pos code board view
    obtain ⟨v,c,run,done,sys,vw⟩ := ih inv (by omega) (board.of_system step.system) (step.view view)
      (.next pre step)
    exact ⟨v,c,by rwa [show p+(k+1) = p+1+k by omega],done,step.system.trans sys,vw⟩

end Libp2p.RandomBelow.RISCV64
