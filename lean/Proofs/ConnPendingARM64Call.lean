import Proofs.ConnPendingARM64Traversal
import Requirements.ConnPendingARM64Equal

namespace Libp2p.ConnPending.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compare_carry)
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def exitSites : List Nat := [35,36,37]

theorem finish {b : Word} {s t : State} {q : Request} (entry : CallBoundary b s q)
    (found : Found b s t (reference q)) :
    let f := roll t exitSites
    Located b t exitSites ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s f.mem ∧ observePath t exitSites = exitTrace b (s.readReg64 .x2) := by
  have initial : Ready b s s.mem := ⟨entry.code,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩
  have final := initial.size entry (reference q)
  simp [exitSites, exitTrace, Located, roll, observePath, stepEffect, write, instructions,
    permitted, accesses, evalAddrMode, expected, found.pc, found.live, found.mem, found.link,
    found.out, found.valueAt, entry.code, entry.write, final.code, final, BitVec.add_assoc]

theorem execution_exists {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    ∃ path,
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s f.mem ∧ observePath s path = events b s q := by
  obtain ⟨_,⟨path,pre,rfl,trace⟩,found⟩ := walk entry
  obtain ⟨post, pc, result, mem, ready, last⟩ := finish entry found
  refine ⟨path ++ exitSites,?_⟩
  dsimp only [events]
  rw [roll_append,observe_append,trace,last]
  exact ⟨pre.append post, pc, result, mem, ready, rfl⟩

noncomputable def callSites {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :=
  Classical.choose (execution_exists entry)

theorem call_execution {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    let path := callSites entry
    let f := roll s path
    Located b s path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = expected s q ∧ Ready b s f.mem ∧ observePath s path = events b s q :=
  Classical.choose_spec (execution_exists entry)

theorem call_size (b : Word) (s : State) (q : Request) :
    (events b s q).length ≤ 23 * q.chain.length + 17 := by
  have h : (scan (s.readReg64 .x0) q (pieces b (s.readReg64 .x1)) q.chain).length ≤ 23 * q.chain.length + 3 :=
    scan_bound _ _ _ 23 (fun _ => Nat.le_refl _) _
  unfold events pathTrace
  repeat' split
  all_goals simp only [startTrace,resetTrace,setupTrace,exitTrace,List.length_append,
    List.length_cons,List.length_nil] <;> omega

end Libp2p.ConnPending.ARM64
