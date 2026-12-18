import Proofs.RandomBelowARM64Round

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

variable {b x n : Word} {d : Relocation} {q : Layout} {s t : State} {k p : Nat}

theorem repeatRounds (h : Inv b x n s t k) (count : k ≤ 64) (pos : 0 < n.toNat)
    (code : loaded b d s.mem)
    (pre : Rounds b d q s p t) :
    ∃ v, Rounds b d q s (p+k) v ∧ Inv b x n s v 0 := by
  induction k generalizing p t with
  | zero => exact ⟨t,pre,h⟩
  | succ k ih =>
    obtain ⟨u,step,inv⟩ := oneRound (q := q) h count pos code
    obtain ⟨v,run,done⟩ := ih inv (by omega) (.next pre step)
    exact ⟨v,by rwa [show p+(k+1) = p+1+k by omega],done⟩

end Libp2p.RandomBelow.ARM64
