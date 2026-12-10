import Proofs.YamuxHeaderRISCV64ClosedCall

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline

/-- Architectural timing allowlist for the scalar handlers in this call.
This classifies instructions; it does not establish a hardware latency model. -/
def timingAllowed : instruction → Bool
  | .LOAD _ | .STORE _ | .SHIFTIOP _ | .ITYPE _ | .JALR _ => true
  | _ => false

theorem instructions_timingAllowed : sites.all (fun site => timingAllowed site.scalar) = true := by
  decide +kernel

theorem fixed_retirement_count : sites.length = 25 := by decide +kernel

/-- The caller return PC is outside every helper instruction site. -/
def ReturnOutside (base target : Address) : Prop :=
  ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target

inductive FirstReturnInterleaves (base target : Address) (safe : Address → Prop) :
    Machine → List Site → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some target) :
      FirstReturnInterleaves base target safe s [] s
  | cpu {s t u : Machine} {site : Site} {events : List Site}
      (notReturned : s.regs.get? .PC ≠ some target) (step : Replay base s [site] t)
      (rest : FirstReturnInterleaves base target safe t events u) :
      FirstReturnInterleaves base target safe s (site :: events) u
  | peer {s t : Machine} {events : List Site} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : FirstReturnInterleaves base target safe (patchByte s a b) events t) :
      FirstReturnInterleaves base target safe s events t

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
