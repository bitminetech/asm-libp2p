import Proofs.PromiseAddARM64Loop
import Requirements.PromiseAddARM64Equal

namespace Libp2p.PromiseAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

def callSites (q : Request) := [0,1] ++ loopSites (slots q)

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s [0,1] ∧ Invariant b s (roll s [0,1]) (s.readReg64 .x1) q.peers.length ∧
    observePath s [0,1] = [(b, []),((b + 4), [])] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, BitVec.add_assoc,
      entry.code, entry.start, entry.running,
      entry.valid.2.2.2, capacity, free]
  all_goals rfl

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s q f.mem ∧ observePath s path = events b s q := by
  obtain ⟨pre, inv, trace⟩ := setup entry
  obtain ⟨tail, pc, result, ready, finish, observed⟩ :=
    scan_table entry q.peers inv 0 (first _).symm
      (by rw [Nat.zero_add, entry.valid.2.2.2]) entry.table
  dsimp only [callSites, events, publicTrace, slots]
  rw [roll_append, observe_append, trace, observed]
  exact ⟨pre.append tail, pc, result, finish, ready, rfl⟩

theorem call_size (q : Request) (v : Valid q) : (callSites q).length ≤ 8 * capacity + 25 := by
  have loop (flags : List Bool) : (loopSites flags).length ≤ 8*flags.length+23 := by
    induction flags with
    | nil => decide
    | cons flag rest ih =>
      cases flag <;> simp [loopSites, foundSites] <;> omega
  have h := loop (slots q)
  have len : (slots q).length = capacity := by simp [slots,v.2.2.2]
  rw [len] at h
  simp only [callSites, List.length_append, List.length_cons, List.length_nil]
  omega

end Libp2p.PromiseAdd.ARM64
