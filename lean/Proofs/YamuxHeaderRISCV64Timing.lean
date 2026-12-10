import Models.YamuxHeaderRISCV64Call
import Proofs.YamuxHeaderRISCV64ClosedCall

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline

theorem instructions_timingAllowed : sites.all (fun site => timingAllowed site.scalar) = true := by
  decide +kernel

theorem fixed_retirement_count : sites.length = 25 := by decide +kernel

theorem interleaving_first_return {base target : Address} {safe : Address → Prop}
    {s t : Machine} {events : List Site} (run : Interleaves base safe s events t)
    (away : ReturnOutside base target)
    (returned : t.regs.get? .PC = some target) : FirstReturnInterleaves base target safe s events t := by
  induction run with
  | done state => exact .done _ returned
  | @cpu s middle final site tail step rest ih =>
    have notReturned : s.regs.get? .PC ≠ some target := by
      cases step with
      | next actual member pc fetched decoded retired tail =>
        rw [pc]
        exact fun eq => away site member (Option.some.inj eq)
    exact .cpu notReturned step (ih returned)
  | peer a b allowed rest ih => exact .peer a b allowed (ih returned)

end Libp2p.YamuxHeader.RISCV64
