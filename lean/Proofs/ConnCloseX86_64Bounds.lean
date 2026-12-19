import Proofs.ConnCloseX86_64Public
import Requirements.ConnCloseX86_64Equal

namespace Libp2p.ConnClose.X86_64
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
    have time : ConnHandle.X86_64.TimingClaim := ConnHandle.X86_64.equal.timing
    obtain ⟨_,_,count⟩ := time.2.2 _ _ _ _ h.entry
    exact Nat.le_trans (Nat.le_of_eq count) (by decide)
  rw [r.1] at eq
  contradiction


end Libp2p.ConnClose.X86_64
