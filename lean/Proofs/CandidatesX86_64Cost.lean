import Proofs.CandidatesX86_64Scan
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}


theorem scoreCost (q : Request) (i : Nat) : (scoreRoute q i).length ≤ 30 := by
  unfold scoreRoute newKey oldKey
  split <;> split <;> split <;> split <;> decide

theorem timeCost (q : Request) (i : Nat) : (timeRoute q i).length ≤ 34 := by
  have use := scoreCost q i
  rw [timeRoute, List.length_append]
  have n : timePath.length = 4 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem backoffCost (q : Request) (i : Nat) : (backoffRoute q i).length ≤ 36 := by
  have use := scoreCost q i
  have alt := timeCost q i
  rw [backoffRoute, List.length_append]
  have n : backoffPath.length = 2 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem refuseCost (q : Request) (i : Nat) : (refuseRoute q i).length ≤ 41 := by
  have use := backoffCost q i
  rw [refuseRoute, List.length_append]
  have n : refusePath.length = 5 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem memberCost (q : Request) (i : Nat) : (memberRoute q i).length ≤ 49 := by
  have use := refuseCost q i
  rw [memberRoute, List.length_append]
  have n : memberPath.length = 8 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem requireCost (q : Request) (i : Nat) : (requireRoute q i).length ≤ 51 := by
  have use := memberCost q i
  rw [requireRoute, List.length_append]
  have n : requirePath.length = 2 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem outboundCost (q : Request) (i : Nat) : (outboundRoute q i).length ≤ 54 := by
  have use := memberCost q i
  have alt := requireCost q i
  rw [outboundRoute, List.length_append]
  have n : outboundPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem streamCost (q : Request) (i : Nat) : (streamRoute q i).length ≤ 57 := by
  have use := outboundCost q i
  rw [streamRoute, List.length_append]
  have n : streamPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem flagCost (q : Request) (i : Nat) : (flagRoute q i).length ≤ 60 := by
  have use := streamCost q i
  rw [flagRoute, List.length_append]
  have n : flagPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem statusCost (q : Request) (i : Nat) : (statusRoute q i).length ≤ 63 := by
  have use := flagCost q i
  rw [statusRoute, List.length_append]
  have n : statusPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem cost (b : Word) (s : Cpu) (q : Request) :
    (events b s q).length ≤ 10 + 96 * q.count := by
  have bound (i : Nat) : (rounds b s q i).length ≤ 2 + 96 * i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have limit := statusCost q i
      rw [rounds, List.length_append]
      unfold visit
      dsimp only
      split <;> simp only [phase,List.length_append,List.length_map,checkPath,emitPath,
        nextPath,List.length_cons,List.length_nil] <;> omega
  have := bound q.count
  simp only [events,phase,List.length_append,List.length_map,checkPath,finishPath,
    List.length_cons,List.length_nil]
  omega

end Libp2p.Candidates.X86_64
