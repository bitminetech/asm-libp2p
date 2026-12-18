import Requirements.ScoreDecayRISCV64Equal
import Proofs.ScoreDecayRISCV64StepStartPath
import Proofs.ScoreDecayRISCV64StepExitPath
import Proofs.ScoreDecayRISCV64StepUnusedPath
import Proofs.ScoreDecayRISCV64StepLivePath
import Proofs.ScoreDecayRISCV64StepAbsentPath
import Proofs.ScoreDecayRISCV64StepUnscoredPath
import Proofs.ScoreDecayRISCV64StepDisabledPath
import Proofs.ScoreDecayRISCV64StepEnabledPath
import Proofs.ScoreDecayRISCV64StepP2Path
import Proofs.ScoreDecayRISCV64StepP3Path
import Proofs.ScoreDecayRISCV64StepP3bPath
import Proofs.ScoreDecayRISCV64StepP4Path
import Proofs.ScoreDecayRISCV64StepMorePath
import Proofs.ScoreDecayRISCV64StepP7Path
import Proofs.ScoreDecayRISCV64StepJumpPath
import Proofs.ScoreDecayRISCV64StepBumpPath
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
variable {v w : Store} {m n : Machine}

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

theorem segment_unique {base stop : Address} {s t u : Machine} {xs ys : List Observation}
    (h : Segment base stop s xs t) (g : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | done => cases g <;> simp_all
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases g with
    | done => simp at len
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      exact ih tail' (Nat.succ.inj len)


theorem timing : sites.all (fun x => timingSafe x.scalar) = true := by decide +kernel

theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Final c p s t
      (reference (fun (w : Store) n => w n) ScoreDecay.write decay c.q c.v) := by
  have witness : Witness c.q decay (Piece c p) (Inv c p s) := by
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
  exact (routePlan c.q).1.execute (s:=s) (v:=c.v) witness ⟨rfl,rfl⟩

theorem deterministic {k : Edge} {x : Machine}
    (h : Piece c p k w x t) (g : Piece c p k w x u) : t = u := by
  obtain ⟨a,pr,l⟩ := h
  obtain ⟨b',r',r0⟩ := g
  cases segment_unique pr r' rfl
  cases he : k.work c.q with
  | nil => simp only [he] at l r0; exact l.symm.trans r0
  | cons j js =>
    cases js with
    | nil =>
      simp only [he] at l r0
      obtain ⟨_,_,_,det,_⟩ := Decay.RISCV64.equal.termination _ _ _ l.entry
      exact (det _ l.run).trans (det _ r0.run).symm
    | cons => simp only [he] at l


end Libp2p.ScoreDecay.RISCV64
