import Proofs.PeerReleaseARM64Loop
import Requirements.PeerReleaseARM64Equal

namespace Libp2p.PeerRelease.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def headerSites (_q : Request) : List Nat :=
  [0, 1, 2]

def callSites (q : Request) := headerSites q ++ loopSites q.count

def header (s : State) (_q : Request) : Memory :=
  s.mem.write32 (s.readReg64 .x2 + 4) 0

theorem setup {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    Located b s (headerSites q) ∧ Invariant b s q (roll s (headerSites q)) 0 ∧
    (roll s (headerSites q)).mem = header s q ∧
    observePath s (headerSites q) = headerTrace b (s.readReg64 .x0) (s.readReg64 .x2) := by
  have init : Ready b s q s.mem := ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have finish := init.state entry
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [headerSites, headerTrace, Located, roll, instructions, header, entry.readCount,
      entry.countWord, displacement, cell_zero, entry.writeState, finish.code, BitVec.add_assoc,
      observePath, stepEffect, load, write, accesses, permitted, evalAddrMode, MemWidth.bytes,
      entry.start, entry.running, entry.code]
  all_goals repeat' first | apply And.intro | exact finish | exact finish.code | exact entry.writeState

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites q
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s q f.mem ∧ observePath s path = events b s q := by
  obtain ⟨pre, inv, mem, trace⟩ := setup entry
  obtain ⟨tail, pc, result, ready, finish, obs⟩ := clearBody entry inv (Nat.zero_add _)
  dsimp only [callSites, events]
  rw [roll_append, observe_append, trace, obs]
  refine ⟨pre.append tail, pc, result, ?_, ready, rfl⟩
  rw [finish, mem, expected]
  rfl

theorem call_size (q : Request) : (callSites q).length ≤ 6 * q.count + 7 := by
  have loop (n : Nat) : (loopSites n).length = 6*n+4 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [loopSites, List.length_append, ih]; change 6 + _ = _; omega
  unfold callSites headerSites
  simp only [List.length_append, loop, List.length_cons, List.length_nil] <;> omega

end Libp2p.PeerRelease.ARM64
