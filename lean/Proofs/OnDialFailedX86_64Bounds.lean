import Proofs.OnDialFailedX86_64Public
import Requirements.OnDialFailedX86_64Equal

namespace Libp2p.OnDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem bounded {tr : Report} (run : Execution rights c s tr u) : Bounded c tr := by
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
  · have time : Conn.X86_64.TimingClaim := Conn.X86_64.equal.timing
    obtain ⟨_,_,count⟩ := time.2.2 _ _ _ _ l.entry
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


end Libp2p.OnDialFailed.X86_64
