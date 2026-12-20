import Proofs.RpcSubARM64Pairs
import Requirements.RpcSubARM64Equal

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel


theorem costAppend (a b : List Stage) : localCost (a ++ b) = localCost a + localCost b := by
  induction a with
  | nil => simp [localCost]
  | cons k _ ih => cases k <;> simp only [List.cons_append,localCost,ih,Nat.add_assoc]

theorem LeaveRun.bound {i : Nat} {xs : LeaveTrace} (r : LeaveRun c i t u xs) :
    leaveCost c i xs ≤ 1006 := by
  rw [leaveCost,r.events]
  exact Nat.le_trans (MeshRemove.ARM64.bound _ _ _) (by decide)

theorem digestLength (j n : Nat) :
    (Hash.ARM64.loopSites j n).length ≤ 4 + 8*n + 0 := by
  induction n generalizing j with
  | zero => exact of_decide_eq_true rfl
  | succ n ih =>
    rw [Hash.ARM64.loopSites,List.length_append]
    have bound := ih (j+1)
    simp only [List.length_map,List.length_cons,List.length_nil]
    omega

theorem Piece.limits {k : Stage} (run : Piece c es s t k) : Within c es (s,t) k := by
  cases k with
  | code => trivial
  | parsePacket => exact Decoding.bound run
  | digest f =>
    change (Hash.ARM64.callTrace c.digest (s,t).1 (topic c.a.q f)).length ≤ 16 + 8*(topic c.a.q f).length
    have h := digestLength 0 (topic c.a.q f).length
    simp only [Hash.ARM64.callTrace,List.length_map,List.length_append,List.length_cons,List.length_nil]
    omega
  | find f =>
    change FindRun c f s t at run
    obtain ⟨_,_,bound,_⟩ := TopicFind.ARM64.equal.termination _ _ _ run.entry
    change (TopicFind.ARM64.events c.find (s,t).1 (query c.a.q f)).length ≤ (10 * (query c.a.q f).count + 14) * (query c.a.q f).entries.length + 16
    exact bound
  | notify f =>
    change NotifyRun c f s t at run
    obtain ⟨_,_,bound,_⟩ := PeerTopic.ARM64.equal.termination _ _ _ run.entry
    change (PeerTopic.ARM64.events c.notify s (notification c.a.q f)).length ≤ 40 + 7*(notification c.a.q f).n
    omega
  | remove i =>
    intro l h
    exact LeaveRun.bound h

theorem Path.limits {ks : List Stage} {tr : Report} (run : Path c es s ks tr u) :
    Limits c es ks tr := by
  induction run with
  | done => trivial
  | next one _ ih => exact ⟨one.limits,ih⟩

end Libp2p.RpcSub.ARM64
