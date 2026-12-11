import Proofs.StreamHandleRISCV64Fetch
import Requirements.StreamHandleRISCV64
import Proofs.WakeAtRISCV64RAM

noncomputable section

namespace Libp2p.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)

variable [placement : Placement]

omit placement in
theorem read_x1 (s : Machine) (word : Address) (known : s.regs.get? .x1 = some word) :
    (rX_bits (r 1)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 word known]

omit placement in
theorem read_x2 (s : Machine) (word : Address) (known : s.regs.get? .x2 = some word) :
    (rX_bits (r 2)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 word known]

omit placement in
theorem read_x5 (s : Machine) (word : Address) (known : s.regs.get? .x5 = some word) :
    (rX_bits (r 5)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 word known]

omit placement in
theorem read_x10 (s : Machine) (word : Address) (known : s.regs.get? .x10 = some word) :
    (rX_bits (r 10)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 word known]

omit placement in
theorem read_x11 (s : Machine) (word : Address) (known : s.regs.get? .x11 = some word) :
    (rX_bits (r 11)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 word known]

omit placement in
theorem write_x1 (s : Machine) (word : Address) :
    (wX_bits (r 1) word).run s = .ok () (put s .x1 word) := rfl

omit placement in
theorem write_x5 (s : Machine) (word : Address) :
    (wX_bits (r 5) word).run s = .ok () (put s .x5 word) := rfl

omit placement in
theorem write_x11 (s : Machine) (word : Address) :
    (wX_bits (r 11) word).run s = .ok () (put s .x11 word) := rfl

theorem prepare_read {base : Address} {s : Machine} {i : Fin 16} {reg : Register}
    (other : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ other

def advanceRegister (base : Address) (i : Fin 16) (s : Machine) (reg : Register)
    (value : RegisterType reg) : Machine :=
  put (put (prepare base i s) reg value) .PC (sequential base i)

theorem materialize_hi {p : LinuxMapping} {s : Machine} {base : Address}
    (ready : FetchContext p s base 6) :
    fetchedStep base 6 s (advanceRegister base 6 s .x5 0x1d3000#64) := by
  apply ready.write_register .x5 _ (by decide)
  exact ShellSize.RISCV64.execute_lui _ (r 5) 0x1d3 _ (write_x5 _ 0x1d3000#64)

theorem materialize_minus39 {p : LinuxMapping} {s : Machine} {base : Address}
    (ready : FetchContext p s base 7) (value : s.regs.get? .x5 = some 0x1d3000#64) :
    fetchedStep base 7 s (advanceRegister base 7 s .x5 0x1d37a7#64) := by
  apply ready.write_register .x5 _ (by decide)
  exact ShellSize.RISCV64.execute_addi _ _ (r 5) (r 5) (1959#12) 0x1d3000#64
    (read_x5 _ _ ((prepare_read (by decide)).trans value)) (write_x5 _ 0x1d37a7#64)

theorem materialize_shift {p : LinuxMapping} {s : Machine} {base : Address}
    (ready : FetchContext p s base 8) (value : s.regs.get? .x5 = some 0x1d37a7#64) :
    fetchedStep base 8 s (advanceRegister base 8 s .x5 (0x1d37a7#64 <<< (12 : Nat))) := by
  apply ready.write_register .x5 _ (by decide)
  let t := prepare base 8 s
  have read : (rX_bits (r 5)).run t = .ok 0x1d37a7#64 t :=
    read_x5 _ _ ((prepare_read (by decide)).trans value)
  change (execute_SHIFTIOP 12 (r 5) (r 5) .SLLI).run t =
    .ok (.Retire_Success ()) (put t .x5 (0x1d37a7#64 <<< (12 : Nat)))
  have bindRun {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
      ((a >>= k : SailM β).run m) = match a.run m with
      | .ok v n => (k v).run n
      | .error e n => .error e n := by
    simp only [EStateM.run, Bind.bind, EStateM.bind]
    cases a m <;> rfl
  have pureRun {α : Type} (a : α) (m : Machine) :
      (pure a : SailM α).run m = .ok a m := rfl
  simp only [execute_SHIFTIOP, bindRun, pureRun, read]
  erw [write_x5 _ (0x1d37a7#64 <<< (12 : Nat))]
  rfl

theorem materialize_minus78 {p : LinuxMapping} {s : Machine} {base : Address}
    (ready : FetchContext p s base 9) (value : s.regs.get? .x5 = some (0x1d37a7#64 <<< (12 : Nat))) :
    fetchedStep base 9 s (advanceRegister base 9 s .x5 0x1d37a6f4e#64) := by
  apply ready.write_register .x5 _ (by decide)
  exact ShellSize.RISCV64.execute_addi _ _ (r 5) (r 5) (-178#12) (0x1d37a7#64 <<< (12 : Nat))
    (read_x5 _ _ ((prepare_read (by decide)).trans value)) (write_x5 _ 0x1d37a6f4e#64)

theorem prepare_descriptor {p : LinuxMapping} {s : Machine} {base frame : Address}
    (ready : FetchContext p s base 11) (stack : s.regs.get? .x2 = some frame) :
    fetchedStep base 11 s (advanceRegister base 11 s .x11 frame) := by
  apply ready.write_register .x11 _ (by decide)
  have zero : (rX_bits (r 0)).run (prepare base 11 s) = .ok 0 (prepare base 11 s) := rfl
  simpa only [BitVec.zero_add] using ShellSize.RISCV64.execute_add (prepare base 11 s)
    (r 0) (r 2) (r 11) 0 frame (put (prepare base 11 s) .x11 frame) zero
    (read_x2 _ _ ((prepare_read (by decide)).trans stack)) (by change (wX_bits (r 11) (0#64 + frame)).run _ = _; rw [BitVec.zero_add]; exact write_x11 _ _)

end Libp2p.StreamHandle.RISCV64
