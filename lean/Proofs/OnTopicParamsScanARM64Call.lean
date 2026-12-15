import Proofs.OnTopicParamsScanARM64Traverse
import Proofs.TopicFindBounds


namespace Libp2p.OnTopicParamsSearch.ARM64
open Libp2p.TopicGet.Scan.ARM64 hiding Word
open Arm64
open Libp2p.TopicFind
open Libp2p.TopicFind.ARM64 (stepEffect load write)
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites : List Nat := [0, 1, 2, 3, 4, 5, 6]
def callSites (q : Request) := headerSites ++ loopSites q q.entries

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s headerSites ∧ Invariant b s q (roll s headerSites) 0 ∧
    observePath s headerSites = headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) := by
  obtain ⟨table,total,head,_,_⟩ := entry.data
  have t := entry.table
  have n := entry.count
  simp at t n
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [headerSites, headerTrace, record, proposal,
    Located, roll, observePath, stepEffect, load, write, instructions,TopicFind.ARM64.instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, BitVec.add_assoc, table, total, head, count_eq, t, n, entry.head,
    entry.start,entry.running]

theorem search_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ Found b s q (reference q) f ∧
    observePath s path =
    headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) ++
    loopTrace b (proposal (s.readReg64 .x1) q) (record (s.readReg64 .x0) q 0)
      (name q) q.entries := by
  obtain ⟨pre, inv, trace⟩ := setup entry
  obtain ⟨steps, found, obs⟩ := traverse (rows := q.entries) entry inv (fun _ h => h) (by simp) entry.data.2.2.2.2
  dsimp only [callSites]
  rw [roll_append,observe_append,trace,obs]
  exact ⟨pre.append steps,found,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ (10 * q.count + 14) * q.entries.length + 16 := by
  have h := scan_bound (name q) 0 [7, 8, 29] (fun _ => [7, 8, 9, 10, 11, 12, 13, 14])
    [15] [16, 17] (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] [26, 27, 28] 10 14
    (fun _ _ => Nat.le_refl _) (fun _ => Nat.le_refl _) 0 (q.entries.map Entry.name)
  rw [name_length,List.length_map] at h
  change (loopSites q q.entries).length ≤ (10 * q.count + 14) * q.entries.length + 3 at h
  simp only [callSites,headerSites,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.OnTopicParamsSearch.ARM64
