import Proofs.OnDialFailedRISCV64Public
import Requirements.OnDialFailedRISCV64Equal
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel

theorem bounded {tr : Report} (run : Execution c p s tr u) : Bounded c p tr := by
  obtain ⟨_,_,_,l,_,r,_⟩ := run
  refine ⟨?_,?_,?_⟩
  · unfold localSteps
    unfold testEvents
    by_cases h : offset c.a.q = 0
    · rw [if_pos h,if_pos (Or.inl h)]
      simp [beginEvents,firstEvents,transportEventsAll,flagWordEvents,transportEvents,phaseEvents,freeEvents,prepareEvents,leadEvents,searchArgsEvents,searchCallEvents,loadOffsetEvents,missEvents,connectionEvents,headerEvents,closingEvents,inactiveEvents,teardownArgsEvents,teardownCallEvents,releaseArgsEvents,releaseCallEvents,restoreEvents]
    · rw [if_neg h]
      split
      · simp [beginEvents,firstEvents,transportEventsAll,flagWordEvents,transportEvents,phaseEvents,freeEvents,prepareEvents,leadEvents,searchArgsEvents,searchCallEvents,loadOffsetEvents,missEvents,connectionEvents,headerEvents,closingEvents,inactiveEvents,teardownArgsEvents,teardownCallEvents,releaseArgsEvents,releaseCallEvents,restoreEvents]
      · split
        · simp [beginEvents,firstEvents,transportEventsAll,flagWordEvents,transportEvents,phaseEvents,freeEvents,prepareEvents,leadEvents,searchArgsEvents,searchCallEvents,loadOffsetEvents,missEvents,connectionEvents,headerEvents,closingEvents,inactiveEvents,teardownArgsEvents,teardownCallEvents,releaseArgsEvents,releaseCallEvents,restoreEvents]
        · split <;> simp [beginEvents,firstEvents,transportEventsAll,flagWordEvents,transportEvents,phaseEvents,freeEvents,prepareEvents,leadEvents,searchArgsEvents,searchCallEvents,loadOffsetEvents,missEvents,connectionEvents,headerEvents,closingEvents,inactiveEvents,teardownArgsEvents,teardownCallEvents,releaseArgsEvents,releaseCallEvents,restoreEvents]
  · have time : Conn.RISCV64.TimingClaim := Conn.RISCV64.equal.timing
    obtain ⟨_,_,count⟩ := time.2.2 _ _ _ l.entry
    rw [count]
    try dsimp only
    repeat' first | split | decide
  · intro t log u eq
    unfold RouteRun at r
    split at r
    · rw [r.2.1] at eq
      contradiction
    · split at r
      · rw [r.2.1] at eq
        contradiction
      obtain ⟨_,_,step,_⟩ := r
      unfold PhaseRun at step
      split at step
      · rw [step.2] at eq
        contradiction
      · obtain ⟨_,_,_,_,_,run',h⟩ := step
        rw [h] at eq
        cases eq
        exact run'.bound


end Libp2p.OnDialFailed.RISCV64
