import Proofs.KeepOutboundRISCV64Boundary
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.KeepOutbound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4500000

theorem GPR.read {s : Machine} {r : GPR} {x : Address} (known : r.get s x) :
    (rX_bits (.Regidx r.idx)).run s = .ok x s := by
  cases r <;>
    simp [GPR.get, GPR.idx, GPR.reg, GPR.cast] at known ⊢ <;>
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ known]

theorem GPR.write (s : Machine) (r : GPR) (x : Address) :
    (wX_bits (.Regidx r.idx) x).run s = .ok () (put s r.reg (r.cast x)) := by
  cases r <;> rfl

theorem GPR.next_ne (r : GPR) : .nextPC ≠ r.reg := by cases r <;> decide
theorem GPR.pc_ne (r : GPR) : .PC ≠ r.reg := by cases r <;> decide
theorem GPR.volatile (r : GPR) : volatile r.reg = true := by cases r <;> rfl

theorem zero_read (s : Machine) : (rX_bits (.Regidx 0)).run s = .ok (0#64) s := rfl

end Libp2p.KeepOutbound.RISCV64
