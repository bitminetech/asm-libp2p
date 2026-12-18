import Proofs.QOpenedARM64Local
import Proofs.QOpenedARM64Start
import Proofs.QOpenedARM64Inbound
namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Done b s t q ∧ Correct q := by
  obtain ⟨u,p,d,m,x,y,z⟩ := start e
  have all : Completes b s q s (route q) := by
    unfold route
    apply code p
    by_cases tag : q.tag = 0
    · rw [if_pos tag] at d ⊢
      exact remoteComplete e tag d m x y
    rw [if_neg tag] at d ⊢
    exact localComplete e tag d m x z
  obtain ⟨v,path,ok⟩ := all
  exact ⟨v,path,ok,correct e.valid⟩

end Libp2p.QOpened.ARM64
