import Proofs.QClosedRISCV64Public
import Requirements.QClosedRISCV64Equal
noncomputable section

namespace Libp2p.QClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel

theorem bounded {tr : Report} (run : Execution c p s tr u) : Bounded c tr := by
  obtain ⟨_,_,_,l,_,r,_⟩ := run
  refine ⟨?_,?_,?_⟩
  · unfold localSteps
    split
    · simp [beginEvents,testEvents,phaseEvents,freeEvents,prepareEvents,leadEvents,searchArgsEvents,searchCallEvents,loadOffsetEvents,missEvents,connectionEvents,headerEvents,closingEvents,teardownArgsEvents,teardownCallEvents,releaseArgsEvents,releaseCallEvents,restoreEvents]
    · split <;> simp [beginEvents,testEvents,phaseEvents,freeEvents,prepareEvents,leadEvents,searchArgsEvents,searchCallEvents,loadOffsetEvents,missEvents,connectionEvents,headerEvents,closingEvents,teardownArgsEvents,teardownCallEvents,releaseArgsEvents,releaseCallEvents,restoreEvents]
  · have time : QConnOf.RISCV64.TimingClaim := QConnOf.RISCV64.equal.timing
    obtain ⟨_,_,count⟩ := time.2 _ _ _ l.entry
    rw [count]
    unfold Call.lookup
    unfold QConnOf.Lookup.stage
    repeat' first | split | decide
  · intro t log u eq
    unfold RouteRun at r
    split at r
    · rw [r.2.1] at eq
      contradiction
    · obtain ⟨_,_,step,_⟩ := r
      unfold PhaseRun at step
      split at step
      · rw [step.2] at eq
        contradiction
      · obtain ⟨_,_,_,_,_,run',h⟩ := step
        rw [h] at eq
        cases eq
        exact run'.bound


end Libp2p.QClosed.RISCV64
