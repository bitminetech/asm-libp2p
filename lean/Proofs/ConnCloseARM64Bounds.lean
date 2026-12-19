import Proofs.ConnCloseARM64Public
import Requirements.ConnCloseARM64Equal

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem bounded {tr : Report} (run : Execution c s tr u) : Bounded c tr := by
  obtain ⟨_,_,_,r,_⟩ := run
  constructor
  · unfold localSteps
    split <;> simp [beginEvents,leadEvents,selectEvents,skipPhaseEvents,restoreEvents,
      teardownCallEvents,markEventsAll,getSlotEvents,readGenEvents,sevenEvents,
      prepareMarkEvents,markEvents,makeHandleCallEvents,notifyEvents,notifyArgsEvents,sendCallEvents]
  intro log eq
  unfold RouteRun at r
  split at r
  · obtain ⟨d,hd,_,t,_,h,_,f,_⟩ := r
    rw [hd] at eq
    cases eq
    refine ⟨t.bound,?_,f.bound⟩
    have time : ConnHandle.ARM64.TimingClaim := ConnHandle.ARM64.equal.timing
    obtain ⟨_,_,count⟩ := time.2.2 _ _ _ _ h.entry
    exact Nat.le_trans (Nat.le_of_eq count) (by decide)
  rw [r.1] at eq
  contradiction


end Libp2p.ConnClose.ARM64
