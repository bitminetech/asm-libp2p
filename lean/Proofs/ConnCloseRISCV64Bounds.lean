import Proofs.ConnCloseRISCV64Public
import Requirements.ConnCloseRISCV64Equal
noncomputable section

namespace Libp2p.ConnClose.RISCV64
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
    have time : ConnHandle.RISCV64.TimingClaim := ConnHandle.RISCV64.equal.timing
    obtain ⟨_,_,count⟩ := time.2.2 _ _ _ h.entry
    exact Nat.le_trans (Nat.le_of_eq count) (by decide)
  rw [r.1] at eq
  contradiction


end Libp2p.ConnClose.RISCV64
