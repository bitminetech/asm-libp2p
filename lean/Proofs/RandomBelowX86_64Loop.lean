import Proofs.RandomBelowX86_64Round

namespace Libp2p.RandomBelow.X86_64
open X86
open Crypto.X86_64 (platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

variable {b x n : Word} {d : Relocation} {q : Layout} {s t : Cpu} {k p : Nat}

theorem repeatRounds (h : Inv b x n s t k) (count : k ≤ 64) (pos : 0 < n.toNat)
    (code : codeAt b d s.mem) (back : canonical (b + 43#64) = true)
    (pre : Rounds b d q s p t) :
    ∃ v, Rounds b d q s (p+k) v ∧ Inv b x n s v 0 := by
  induction k generalizing p t with
  | zero => exact ⟨t,pre,h⟩
  | succ k ih =>
    obtain ⟨u,step,inv⟩ := oneRound (q := q) h count pos code back
    obtain ⟨v,run,done⟩ := ih inv (by omega) (.next pre step)
    exact ⟨v,by rwa [show p+(k+1) = p+1+k by omega],done⟩

end Libp2p.RandomBelow.X86_64
