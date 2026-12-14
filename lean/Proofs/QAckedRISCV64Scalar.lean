import Proofs.QAckedRISCV64Boundary
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.QAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)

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

theorem execute_sltu (s : Machine) {a b : Address} (src rhs dst : GPR)
    (left : (rX_bits (.Regidx src.idx)).run s = .ok a s)
    (right : (rX_bits (.Regidx rhs.idx)).run s = .ok b s) :
    let v := if a.toNat < b.toNat then 1#64 else 0#64
    (execute_RTYPE (.Regidx rhs.idx) (.Regidx src.idx) (.Regidx dst.idx) .SLTU).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.cast v)) := by
  simp only [execute_RTYPE, run_bind, run_pure, left, right, RETIRE_SUCCESS]
  have comparison : zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b)) =
      (if a.toNat < b.toNat then 1#64 else 0#64) := by
    by_cases small : a.toNat < b.toNat <;>
      simp [zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult, small, bool_to_bit] <;> decide
  erw [comparison, dst.write]

theorem execute_and (s : Machine) {a b : Address} (src rhs dst : GPR)
    (left : (rX_bits (.Regidx src.idx)).run s = .ok a s)
    (right : (rX_bits (.Regidx rhs.idx)).run s = .ok b s) :
    (execute_RTYPE (.Regidx rhs.idx) (.Regidx src.idx) (.Regidx dst.idx) .AND).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.cast (a &&& b))) := by
  simp only [execute_RTYPE, run_bind, run_pure, left, right, RETIRE_SUCCESS]
  erw [dst.write]

theorem execute_sub (s : Machine) {a b : Address} (src rhs dst : GPR)
    (left : (rX_bits (.Regidx src.idx)).run s = .ok a s)
    (right : (rX_bits (.Regidx rhs.idx)).run s = .ok b s) :
    (execute_RTYPE (.Regidx rhs.idx) (.Regidx src.idx) (.Regidx dst.idx) .SUB).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.cast (a - b))) := by
  simp only [execute_RTYPE, run_bind, run_pure, left, right, RETIRE_SUCCESS]
  erw [dst.write]

end Libp2p.QAcked.RISCV64
