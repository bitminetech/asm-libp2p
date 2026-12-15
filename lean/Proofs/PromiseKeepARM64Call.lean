import Proofs.PromiseKeepARM64Loop
import Requirements.PromiseKeepARM64Equal

namespace Libp2p.PromiseKeep.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

def callSites (q : Request) := [0,1,2] ++ loopSites 0 q.count (slots q)

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s [0,1,2] ∧ Invariant b s (roll s [0,1,2]) (s.readReg64 .x1) q.entries.length q s.mem 12 ∧
    observePath s [0,1,2] = [(b, []), ((b + 4), []), ((b + 8), [.read (s.readReg64 .x0) 8])] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, BitVec.add_assoc,
      entry.code, entry.start, entry.running,
      entry.fields.1, entry.readInput, entry.valid.2.2, capacity, free]
  all_goals rfl

private theorem origin (p a : Word) (n : Nat) (xs : List Tag) :
    loopSites p n xs = loopSites a n xs := by
  induction xs generalizing p a with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.append (visitSites n x)) (ih (p+56) (a+56))

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s q f.mem ∧ observePath s path = events b s q := by
  obtain ⟨pre, inv, trace⟩ := setup entry
  obtain ⟨tail, pc, result, ready, finish, observed⟩ :=
    scan_table entry q.entries ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ inv 0 (fun _ _ => rfl) (first _).symm
      (by rw [Nat.zero_add, entry.valid.2.2]) entry.table
  dsimp only [callSites, events, publicTrace, slots]
  rw [origin 0 (s.readReg64 .x1), roll_append, observe_append, trace, observed]
  exact ⟨pre.append tail, pc, result, finish, ready, rfl⟩


theorem call_size (q : Request) (v : Valid q) : (callSites q).length ≤ 342 * capacity + 7 := by
  have bytes (i left : Nat) : (byteSites i left).length ≤ 10 * left + 2 := by
    induction left generalizing i with
    | zero => simp [byteSites,compareBytes]
    | succ n ih =>
      have h := ih (i+1)
      simp only [byteSites, compareBytes, List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega
  have visitSize (tag : Tag) : (visitSites q.count tag).length ≤ 342 := by
    have h := bytes 0 q.count
    have lim := v.2.1
    cases tag with
    | vacant | other => simp [visitSites]
    | checked bit => cases bit <;> simp [visitSites,finishSites] <;> omega
  have loop (p : Word) (tags : List Tag) : (loopSites p q.count tags).length ≤ 342*tags.length+4 := by
    induction tags generalizing p with
    | nil => simp [loopSites,scan]
    | cons tag rest ih =>
      have h := ih (p+56)
      have bound := visitSize tag
      simp only [loopSites, scan, List.length_append, List.length_cons] at h ⊢
      omega
  have h := loop 0 (slots q)
  have len : (slots q).length = capacity := by simp [slots,v.2.2]
  rw [len] at h
  simp only [callSites, List.length_append, List.length_cons, List.length_nil]
  omega

end Libp2p.PromiseKeep.ARM64
