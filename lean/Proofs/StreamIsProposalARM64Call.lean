import Proofs.StreamIsProposalARM64Bytes
import Proofs.StreamIsProposalBounds
import Requirements.StreamIsProposalARM64Equal

namespace Libp2p.StreamIsProposal.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def exitSites : List Nat := [23, 24, 25]
def checked (q : Request) := if q.entry.length = q.count then [11] ++ byteSites (name q) q.entry.name else []
def verdict (q : Request) : List Nat := if q.entry.name = name q then [] else [22]
def callSites (q : Request) := (headerSites ++ (checked q ++ verdict q)) ++ exitSites

theorem acceptedLength {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q)
    (len : q.entry.length = q.count) :
    Located b s (headerSites ++ [11]) ∧ BytesAt b s q (roll s (headerSites ++ [11])) 0 ∧
    observePath s (headerSites ++ [11]) = headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) ++ [(b+44,[])] := by
  obtain ⟨length,head,skip,_,_⟩ := entry.data
  have n := entry.skip
  simp at n
  have eq : BitVec.ofNat 64 q.entry.length = BitVec.ofNat 64 q.count := by
    rw [eq_word (by have := length_bound entry.valid; omega) (by have := count_bound entry.valid; omega)]
    exact len
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals simp [headerSites, headerTrace, proposal, Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc, length, head, skip,
    count_eq, n, entry.length, entry.head, entry.start, entry.running, eq, len]

theorem rejectedLength {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q)
    (len : q.entry.length ≠ q.count) :
    Located b s headerSites ∧ Miss b s (roll s headerSites) ∧
    observePath s headerSites = headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) := by
  obtain ⟨length,head,skip,_,_⟩ := entry.data
  have n := entry.skip
  simp at n
  have eq : BitVec.ofNat 64 q.entry.length ≠ BitVec.ofNat 64 q.count := by
    rw [ne_eq, eq_word (by have := length_bound entry.valid; omega) (by have := count_bound entry.valid; omega)]
    exact len
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Miss.mk
  all_goals simp [headerSites, headerTrace, proposal, Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc, length, head, skip,
    count_eq, n, entry.length, entry.head, entry.start, entry.running, eq, len]

theorem mismatch {b : Word} {s t : State} {q : Request}
    (entry : CallBoundary b s q) (inv : Miss b s t) :
    Located b t [22] ∧ Found b s 0 (roll t [22]) ∧
    observePath t [22] = [(b+88,[])] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, entry.code, flags_adv, compare_z, BitVec.add_assoc, inv.pc, inv.live, inv.mem, inv.out, inv.link]

theorem compare_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := headerSites ++ (checked q ++ verdict q)
    Located b s path ∧ Found b s (reference q) (roll s path) ∧
    observePath s path = headerTrace b (s.readReg64 .x0) (s.readReg64 .x1) ++ compareTrace b (proposal (s.readReg64 .x1) q) (s.readReg64 .x0) q := by
  dsimp only
  by_cases len : q.entry.length = q.count
  · obtain ⟨start, inv, pre⟩ := acceptedLength entry len
    obtain ⟨_, _, _, left, right⟩ := entry.data
    obtain ⟨run, result, obs⟩ := bytes (xs := name q) (ys := q.entry.name) entry inv len.symm
      (by simp) (by simp [len]) (by simpa using left) (by simpa using right)
    simp only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at obs
    have subrun := start.append run
    by_cases hit : q.entry.name = name q
    · rw [if_pos hit.symm] at result
      simp only [checked,verdict,compareTrace,reference,if_pos len,if_pos hit,List.append_nil,
        ← List.append_assoc]
      refine ⟨subrun, by rw [roll_append]; exact result, ?_⟩
      rw [observe_append,pre,obs]
      rfl
    · rw [if_neg (Ne.symm hit)] at result
      obtain ⟨endRun, final, tail⟩ := mismatch entry result
      simp only [checked,verdict,compareTrace,reference,if_pos len,if_neg hit,← List.append_assoc]
      rw [roll_append,roll_append,observe_append,observe_append,pre,obs,roll_append s (headerSites ++ [11]) (byteSites (name q) q.entry.name),tail]
      refine ⟨subrun.append ?_,final,rfl⟩
      rw [roll_append]
      exact endRun
  · have miss : q.entry.name ≠ name q := fun h => len (by simpa using congrArg List.length h)
    obtain ⟨start, inv, pre⟩ := rejectedLength entry len
    obtain ⟨endRun, final, tail⟩ := mismatch entry inv
    simp only [checked,verdict,compareTrace,reference,if_neg len,if_neg miss,List.nil_append]
    rw [roll_append,observe_append,pre,tail]
    exact ⟨start.append endRun,final,rfl⟩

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
  obtain ⟨pre, found, trace⟩ := compare_execution entry
  obtain ⟨post, pc, result, mem, ready, last⟩ := finish entry found
  dsimp only [callSites, events]
  rw [roll_append,observe_append,trace,last]
  exact ⟨pre.append post,pc,result,mem,ready,rfl⟩

theorem call_size (q : Request) : (callSites q).length ≤ 10 * q.count + 24 := by
  have h := comparison_bound [12, 13] (fun _ _ => [14, 15, 16, 17, 18, 19]) [20, 21] 10
    (fun _ _ => by simp) 0 0 (name q) q.entry.name
  rw [name_length] at h
  change (byteSites (name q) q.entry.name).length ≤ 10 * q.count + 2 at h
  unfold callSites checked verdict
  split <;> split <;> simp only [headerSites,exitSites,List.length_append,List.length_cons,List.length_nil] <;> omega

end Libp2p.StreamIsProposal.ARM64
