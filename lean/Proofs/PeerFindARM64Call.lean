import Requirements.PeerFindARM64Call
import Proofs.ByteComparisonARM64Equal

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open VarintLength.ARM64 (read64_after_write64)

theorem Run.append {base : Address} {s t final : State} {first tail : List Event}
    (initial : Run base first s t) (suffix : Run base tail t final) :
    Run base (first ++ tail) s final := by
  induction initial with
  | done => exact suffix
  | wrapper i pc live fetched grant _ ih => exact .wrapper i pc live fetched grant (ih suffix)
  | comparator entry link compare _ ih =>
    rw [List.append_assoc]
    exact .comparator entry link compare (ih suffix)

def compareEntry (base : Address) (s : State) : State :=
  (s.writeReg64 .lr (resume base)).setPC (compareAt base)

theorem branch_to_comparator {base : Address} {s : State}
    (pc : s.pc = site base 31) (live : s.status = .Running)
    (image : HasImage base s.mem) :
    Run base [(site base 31, [])] s (compareEntry base s) := by
  have loaded := fetch image (⟨31, by decide⟩ : Fin words.length)
  have step : (program base).evalInst instructions[31]! s = compareEntry base s := by
    change (program base).evalInst (.bl (-31020)) s = _
    simp only [Program.evalInst, execInstWithSvc, compareEntry, pc]
    change (s.writeReg64 .lr (site base 31 + 4#64)).setPC (site base 31 + (-31020#64)) = _
    rw [call_target]
    have next : site base 31 + 4#64 = resume base := by
      change base + 124#64 + 4#64 = base + 128#64
      rw [BitVec.add_assoc]
      rfl
    rw [next]
  have grant : granted s instructions[31]! := by simp [instructions, granted, accessAt]
  rw [← step]
  have run := Run.wrapper (⟨31, by decide⟩ : Fin words.length) pc live (pc ▸ loaded) grant
    (Run.done ((program base).evalInst instructions[31]! s))
  simpa only [pc, show accessAt s instructions[31]! = [] from rfl] using run

theorem run_comparator {base : Address} {ready : State}
    (entry : ByteComparison.ARM64.Entry (compareAt base) ready)
    (link : ready.readReg64 .lr = resume base)
    {same : Bool} (value : ByteComparison.ARM64.outcome ready = some same) :
    ∃ returned, Run base (ByteComparison.ARM64.invocationEvents (compareAt base) ready) ready returned ∧
      returned.pc = resume base ∧ returned.status = ready.status ∧ returned.sp = ready.sp ∧
      returned.readReg64 .x29 = ready.readReg64 .x29 ∧
      ByteComparison.ARM64.Stable ready returned ∧
      returned.readReg64 .x0 = 0#64 ∧
      returned.mem = (ByteComparison.ARM64.frameMemory ready).write64
        (ready.readReg64 output) (ByteEquality.ARM64.resultValue same) ∧
      returned.mem.read64 (ready.readReg64 output) = ByteEquality.ARM64.resultValue same := by
  obtain ⟨returned, run, _, abi, memory, status⟩ := ByteComparison.ARM64.invocation_abi entry
  obtain ⟨returnPC, live, stack, fp, _, stable⟩ := abi
  rw [value] at memory status
  have ret : Run base (ByteComparison.ARM64.invocationEvents (compareAt base) ready) ready returned := by
    have joined := Run.comparator entry link run (Run.done returned)
    simpa using joined
  refine ⟨returned, ret, returnPC.trans link, live, stack, fp, stable, ?_, memory, ?_⟩
  · simpa [ByteComparison.ARM64.statusWord] using status
  · rw [memory]
    apply read64_after_write64

#print axioms run_comparator

end Libp2p.PeerFind.ARM64
