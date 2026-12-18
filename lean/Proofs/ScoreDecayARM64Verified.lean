import Requirements.ScoreDecayARM64Equal
import Proofs.ScoreDecayGuard
import Proofs.ScoreDecayARM64StepStartPath
import Proofs.ScoreDecayARM64StepExitPath
import Proofs.ScoreDecayARM64StepUnusedPath
import Proofs.ScoreDecayARM64StepLivePath
import Proofs.ScoreDecayARM64StepAbsentPath
import Proofs.ScoreDecayARM64StepUnscoredPath
import Proofs.ScoreDecayARM64StepDisabledPath
import Proofs.ScoreDecayARM64StepEnabledPath
import Proofs.ScoreDecayARM64StepP2Path
import Proofs.ScoreDecayARM64StepP3Path
import Proofs.ScoreDecayARM64StepP3bPath
import Proofs.ScoreDecayARM64StepP4Path
import Proofs.ScoreDecayARM64StepMorePath
import Proofs.ScoreDecayARM64StepP7Path
import Proofs.ScoreDecayARM64StepJumpPath
import Proofs.ScoreDecayARM64StepBumpPath
namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem verified (e : Boundary b s q v) :
    ∃ t, Run b s q v t ∧ Final s q t (reference (fun (w : Store) n => w n) ScoreDecay.write decay q v) := by
  have witness : Witness q decay (Piece b s q) (Inv b s q v) := by
    intro k
    cases k with
    | start => exact stepStart e
    | exit => exact stepExit e
    | unused i => exact stepUnused e i
    | live i => exact stepLive e i
    | absent i j => exact stepAbsent e i j
    | unscored i j => exact stepUnscored e i j
    | disabled i j => exact stepDisabled e i j
    | enabled i j => exact stepEnabled e i j
    | p2 i j => exact stepP2 e i j
    | p3 i j => exact stepP3 e i j
    | p3b i j => exact stepP3b e i j
    | p4 i j => exact stepP4 e i j
    | more i j => exact stepMore e i j
    | p7 i => exact stepP7 e i
    | jump i => exact stepJump e i
    | bump i => exact stepBump e i
  exact (routePlan q).1.execute (s:=s) (v:=v) witness ⟨rfl,rfl⟩

theorem deterministic {k : Edge} {x : State}
    (h : Piece b s q k w x t) (g : Piece b s q k w x u) : t = u := by
  obtain ⟨a,p,l⟩ := h
  obtain ⟨b',r',r0⟩ := g
  cases segment_unique p r' rfl
  cases he : k.work q with
  | nil => simp only [he] at l r0; exact l.symm.trans r0
  | cons j js =>
    cases js with
    | nil =>
      simp only [he] at l r0
      obtain ⟨_,_,_,det,_⟩ := Decay.ARM64.equal.termination _ _ l.entry
      exact (det _ l.run).trans (det _ r0.run).symm
    | cons => simp only [he] at l

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.ScoreDecay.ARM64
