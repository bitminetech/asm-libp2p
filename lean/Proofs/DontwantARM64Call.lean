import Proofs.DontwantARM64Traverse
import Proofs.DontwantBounds
import Requirements.DontwantARM64Equal

namespace Libp2p.Dontwant.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def exitSites : List Nat := [36, 37, 38]
def callSites (q : Request) := headerSites ++ loopSites q q.entries ++ exitSites

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s headerSites ∧ Invariant b s q (roll s headerSites) 0 ∧
    observePath s headerSites = headerTrace b (s.readReg64 .x0) (s.readReg64 .x2) := by
  obtain ⟨num,start,now,ttl,peer,count,_,_⟩ := entry.data
  obtain ⟨g4,g5⟩ := entry.args
  have g0 := entry.header 1176 (by simp)
  have g1 := entry.header 1480 (by simp)
  have g2 := entry.header 1568 (by simp)
  have g3 := entry.header 1184 (by simp)
  simp at num start now ttl count g0 g1 g2 g3 g5
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, BitVec.add_assoc, headerSites, headerTrace, proposal, record_start, num, start, now, ttl, peer, count, g0, g1, g2, g3, g4, g5, entry.start, entry.running]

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
  obtain ⟨steps, found, obs⟩ := traverse (rows := q.entries) entry inv (fun _ h => h) (by simp) entry.data.2.2.2.2.2.2.2
  obtain ⟨post, pc, result, mem, ready, last⟩ := finish entry found
  dsimp only [callSites, events]
  rw [List.append_assoc,roll_append,roll_append,observe_append,observe_append,trace,obs,last,
    List.append_assoc]
  exact ⟨pre.append (steps.append post),pc,result,mem,ready,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ (10 * q.count + 22) * q.entries.length + 20 := by
  have h := scan_bound q 0 [11, 33, 34] (fun _ => [11, 12, 13, 14]) (fun _ => [15, 16, 17, 18]) [19] [20, 21]
    (fun _ _ => [22, 23, 24, 25, 26, 27]) [28, 29] [30, 31, 32] [35] 10 22
    (fun _ _ => by simp) (fun _ => by simp) (fun _ => 0) 0 q.entries
  change (loopSites q q.entries).length ≤ (10 * q.count + 22) * q.entries.length + 3 at h
  simp only [callSites,headerSites,exitSites,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.Dontwant.ARM64
