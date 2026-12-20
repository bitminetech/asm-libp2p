import Proofs.RpcSubRISCV64Pairs
import Requirements.RpcSubRISCV64Equal
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel



theorem costAppend (a b : List Stage) : localCost (a ++ b) = localCost a + localCost b := by
  induction a with
  | nil => simp [localCost]
  | cons k _ ih => cases k <;> simp only [List.cons_append,localCost,ih,Nat.add_assoc]

theorem LeaveRun.bound {i : Nat} {xs : LeaveTrace} (r : LeaveRun c p i t u xs) :
    leaveCost c i xs ≤ 1006 := by
  obtain ⟨l,m,n,all⟩ := MeshRemove.RISCV64.verified (c.leave i)
  obtain ⟨v,ok⟩ := all r.entry
  obtain ⟨a,b,d,_⟩ := ok.unique _ _ _ _ r.ran
  rw [leaveCost,a,b,d];exact ok.bound

theorem digestLength (j n : Nat) :
    (Hash.RISCV64.loopSites j n).length ≤ 4 + 8*n + 0 := by
  induction n generalizing j with
  | zero => exact of_decide_eq_true rfl
  | succ n ih =>
    rw [Hash.RISCV64.loopSites,List.length_append]
    have bound := ih (j+1)
    simp only [List.length_map,List.length_cons,List.length_nil]
    omega

theorem Piece.limits {k : Stage} (run : Piece c p es s t k) : Within c es (s,t) k := by
  cases k with
  | code => trivial
  | parsePacket => exact Decoding.bound run
  | digest f =>
    change (Hash.RISCV64.trace (c.hashInput (topic c.a.q f))).length ≤ 16 + 8*(topic c.a.q f).length
    have h := digestLength 0 (topic c.a.q f).length
    simp only [Hash.RISCV64.callTrace,List.length_map,List.length_append,List.length_cons,List.length_nil,Hash.RISCV64.trace,Hash.RISCV64.initialSites,Call.hashInput]
    omega
  | find f =>
    change FindRun c p f s t at run
    obtain ⟨_,_,bound,_⟩ := TopicFind.RISCV64.equal.termination _ _ _ _ _ _ _ _ run.entry
    change (TopicFind.RISCV64.publicTrace c.find c.a.state (c.frame+192) (c.frame+464) (query c.a.q f)).length ≤ (10 * (query c.a.q f).count + 14) * (query c.a.q f).entries.length + 16
    refine Nat.le_trans bound ?_
    have count := Nat.mul_le_mul_right (query c.a.q f).entries.length (show 8*(query c.a.q f).count + 11 ≤ 10*(query c.a.q f).count+14 by omega)
    omega
  | notify f =>
    change NotifyRun c p f s t at run
    obtain ⟨_,_,bound,_⟩ := PeerTopic.RISCV64.equal.termination _ _ _ run.entry
    change (PeerTopic.RISCV64.events (c.event f)).length ≤ 40 + 7*(notification c.a.q f).n
    exact bound
  | remove i =>
    intro r l h
    exact LeaveRun.bound h

theorem Path.limits {ks : List Stage} {tr : Report} (run : Path c p es s ks tr u) :
    Limits c es ks tr := by
  induction run with
  | done => trivial
  | next one _ ih => exact ⟨one.limits,ih⟩

end Libp2p.RpcSub.RISCV64
