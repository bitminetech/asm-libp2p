import Proofs.RpcMsgX86_64Pairs
import Requirements.RpcMsgX86_64Equal

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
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

theorem digestLength (j n : Nat) :
    (Hash.X86_64.loopSites j n).length ≤ 4 + 8*n + 1 := by
  induction n generalizing j with
  | zero => exact of_decide_eq_true rfl
  | succ n ih =>
    rw [Hash.X86_64.loopSites,List.length_append]
    have bound := ih (j+1)
    simp only [List.length_map,List.length_cons,List.length_nil]
    omega

theorem Piece.limits {k : Stage} (run : Piece rights c es s t k) : Within c es (s,t) k := by
  cases k with
  | code => trivial
  | parsePacket => exact Decoding.bound run
  | digest f =>
    change (Hash.X86_64.callTrace c.digest (s,t).1 (topic c.a.q f)).length ≤ 16 + 8*(topic c.a.q f).length
    have h := digestLength 0 (topic c.a.q f).length
    simp only [Hash.X86_64.callTrace,List.length_map,List.length_append,List.length_cons,List.length_nil]
    omega
  | find f =>
    change FindRun rights c f s t at run
    obtain ⟨_,_,bound,_⟩ := TopicFind.X86_64.equal.termination _ _ _ _ run.entry
    change (TopicFind.X86_64.events c.find (s,t).1 (query c.a.q f)).length ≤ (10 * (query c.a.q f).count + 14) * (query c.a.q f).entries.length + 16
    refine Nat.le_trans bound ?_
    have count := Nat.mul_le_mul_right (query c.a.q f).entries.length (show 8*(query c.a.q f).count + 13 ≤ 10*(query c.a.q f).count+14 by omega)
    omega
  | alloc f =>
    change AllocRun rights c f s t at run
    obtain ⟨_,_,bound,_⟩ := HeapAlloc.X86_64.equal.termination _ _ _ _ run.entry
    change (HeapAlloc.X86_64.events c.alloc s (messageHeap c.a.q f)).length ≤ 2600
    exact bound
  | penalty i =>
    intro r l h
    obtain ⟨_,_,bound,_⟩ := ScoreInvalid.X86_64.equal.termination _ _ _ _ h.entry
    rw [h.trace]
    exact bound

theorem Path.limits {ks : List Stage} {tr : Report} (run : Path rights c es s ks tr u) :
    Limits c es ks tr := by
  induction run with
  | done => trivial
  | next one _ ih => exact ⟨one.limits,ih⟩

end Libp2p.RpcMsg.X86_64
