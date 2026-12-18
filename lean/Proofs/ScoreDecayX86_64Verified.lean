import Requirements.ScoreDecayX86_64Equal
import Proofs.ScoreDecayGuard
import Proofs.ScoreDecayX86_64StepStartPath
import Proofs.ScoreDecayX86_64StepExitPath
import Proofs.ScoreDecayX86_64StepUnusedPath
import Proofs.ScoreDecayX86_64StepLivePath
import Proofs.ScoreDecayX86_64StepAbsentPath
import Proofs.ScoreDecayX86_64StepUnscoredPath
import Proofs.ScoreDecayX86_64StepDisabledPath
import Proofs.ScoreDecayX86_64StepEnabledPath
import Proofs.ScoreDecayX86_64StepP2Path
import Proofs.ScoreDecayX86_64StepP3Path
import Proofs.ScoreDecayX86_64StepP3bPath
import Proofs.ScoreDecayX86_64StepP4Path
import Proofs.ScoreDecayX86_64StepMorePath
import Proofs.ScoreDecayX86_64StepP7Path
import Proofs.ScoreDecayX86_64StepJumpPath
import Proofs.ScoreDecayX86_64StepBumpPath
namespace Libp2p.ScoreDecay.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem verified (e : Boundary r b s q v) :
    ∃ t, Run r b s q v t ∧ Final s q t (reference (fun (w : Store) n => w n) ScoreDecay.write decay q v) := by
  have witness : Witness q decay (Piece r b s q) (Inv b s q v) := by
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

theorem deterministic {k : Edge} {x : Cpu}
    (h : Piece r b s q k w x t) (g : Piece r b s q k w x u) : t = u := by
  obtain ⟨a,p,l⟩ := h
  obtain ⟨b',r',r0⟩ := g
  cases segment_unique p r' rfl
  cases he : k.work q with
  | nil => simp only [he] at l r0; exact l.symm.trans r0
  | cons j js =>
    cases js with
    | nil =>
      simp only [he] at l r0
      obtain ⟨_,_,_,det,_⟩ := Decay.X86_64.equal.termination _ _ l.entry
      exact (det _ l.run).trans (det _ r0.run).symm
    | cons => simp only [he] at l

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.ScoreDecay.X86_64
