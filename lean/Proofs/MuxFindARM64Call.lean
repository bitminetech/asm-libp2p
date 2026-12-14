import Proofs.MuxFindARM64Loop
import Requirements.MuxFindARM64Equal

namespace Libp2p.MuxFind.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites : List Nat := [0,1,2,3,4,5]
def exitSites : List Nat := [20,21,22]
def callSites (q : Request) := headerSites ++ loopSites q q.chain ++ exitSites

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s headerSites ∧ Invariant b s q (roll s headerSites) q.chain ∧
    observePath s headerSites = headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) := by
  obtain ⟨table,_,head,id,side,_⟩ := entry.data
  have t := entry.table
  have i := entry.id
  have a := entry.side
  simp at t i a
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals simp [headerSites, headerTrace, Located, roll, observePath, stepEffect, write, load,
    instructions, permitted, accesses, evalAddrMode, entry.start, entry.running, entry.code,
    table, head, id, side, t, entry.head, i, a, BitVec.add_assoc]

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
  obtain ⟨steps, found, obs⟩ := traverse entry inv (fun _ h => h) entry.data.2.2.2.2.2
  obtain ⟨post, pc, result, mem, ready, last⟩ := finish entry found
  dsimp only [callSites, events]
  rw [List.append_assoc,roll_append,roll_append,observe_append,observe_append,trace,obs,last,
    List.append_assoc]
  exact ⟨pre.append (steps.append post),pc,result,mem,ready,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ 13 * q.chain.length + 12 := by
  have h : (loopSites q q.chain).length ≤ 13 * q.chain.length + 3 :=
    scan_bound 0 q [6,7,19] (fun _ => [6,7,8,9,10,11,12]) (fun _ => [13,14,15,16])
      (fun _ => [17,18]) 13 (fun _ => Nat.le_refl _) q.chain
  simp only [callSites,headerSites,exitSites,List.length_append,List.length_cons,List.length_nil]
  omega

end Libp2p.MuxFind.ARM64
