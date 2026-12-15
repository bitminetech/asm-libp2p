import Proofs.IdxFindARM64Traverse
import Proofs.IdxFindBounds
import Requirements.IdxFindARM64Equal

namespace Libp2p.IdxFind.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def exitSites : List Nat := [33, 34, 35]
def callSites (q : Request) := headerSites ++ loopSites q q.entries ++ exitSites

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s headerSites ∧ Invariant b s q (roll s headerSites) 0 ∧
    observePath s headerSites = headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) := by
  obtain ⟨idx,slots,table,stride,homeAt,count,_,_⟩ := entry.data
  have g0 := entry.header 0 (by decide)
  have g1 := entry.header 1 (by decide)
  have g2 := entry.header 2 (by decide)
  have g3 := entry.header 3 (by decide)
  have g4 := entry.header 4 (by decide)
  have g5 := entry.header 5 (by decide)
  simp at slots table stride homeAt count g0 g1 g2 g3 g4 g5
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [headerSites, headerTrace, record, proposal,
    Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, BitVec.add_assoc, idx, slots, table, stride, homeAt, count, initial, g0, g1, g2, g3, g4, g5,
    entry.start,entry.running]

theorem finish {b : Word} {s t : State} {q : Request} (entry : CallBoundary b s q)
    (found : Found b s (reference q) t) :
    let f := roll t exitSites
    Located b t exitSites ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s f.mem ∧ observePath t exitSites = exitTrace b (s.readReg64 .x2) := by
  have initial : Ready b s s.mem := ⟨entry.code,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  have final := initial.size entry (reference q)
  simp [exitSites, exitTrace, Located, roll, observePath, stepEffect, write, instructions,
    permitted, accesses, evalAddrMode, expected, found.pc, found.live, found.mem, found.link,
    found.out, found.valueAt, entry.code, entry.write, final.code, final, BitVec.add_assoc]

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s f.mem ∧ observePath s path = events b s q := by
  obtain ⟨pre, inv, trace⟩ := setup entry
  obtain ⟨steps, found, obs⟩ := traverse (rows := q.entries) entry inv (fun _ h => h) (by simp) (by simp) entry.data.2.2.2.2.2.2.2
  obtain ⟨post, pc, result, mem, ready, last⟩ := finish entry found
  dsimp only [callSites, events]
  rw [List.append_assoc,roll_append,roll_append,observe_append,observe_append,trace,obs,last,
    List.append_assoc]
  exact ⟨pre.append (steps.append post),pc,result,mem,ready,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ (10 * q.count + 22) * q.entries.length + 20 := by
  have h := scan_bound (name q) 0 [9, 10, 11, 32] (fun _ => [9, 10, 11, 12, 13, 14, 15, 16])
    [17] [18, 19] (fun _ _ => [20, 21, 22, 23, 24, 25]) [26, 27] [28, 29, 30, 31] 10 22
    (fun _ _ => by simp) (fun _ => by simp) (fun _ => 0) 0 (q.entries.map Entry.name)
  rw [name_length,List.length_map] at h
  change (loopSites q q.entries).length ≤ (10 * q.count + 22) * q.entries.length + 4 at h
  simp only [callSites,headerSites,exitSites,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.IdxFind.ARM64
