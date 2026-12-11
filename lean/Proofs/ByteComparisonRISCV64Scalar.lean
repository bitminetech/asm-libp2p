import Proofs.ByteComparisonRISCV64Fetch

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

open Libp2p.Copy.RISCV64 (executeScalar)
open Discv5.RISCV64.LinuxRAM (run_bind run_pure)

private theorem execute_sub (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

private theorem execute_addi (s after : Machine) (src dst : regidx) (imm : BitVec 12) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value + sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, read, write, run_pure, RETIRE_SUCCESS]

inductive Binary : Index → regidx → regidx → regidx → (BitVec 64 → BitVec 64 → BitVec 64) → Prop where
  | leftCapacity : Binary 8 (.Regidx 7) (.Regidx 28) (.Regidx 7) (· - ·)
  | rightCapacity : Binary 13 (.Regidx 7) (.Regidx 28) (.Regidx 7) (· - ·)

theorem binaryEffect {i : Index} {left right dst : regidx}
    {op : BitVec 64 → BitVec 64 → BitVec 64} (which : Binary i left right dst op)
    {s after : Machine} {x y : BitVec 64}
    (first : (rX_bits left).run s = .ok x s) (second : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (op x y)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> exact execute_sub s after _ _ _ x y first second write

inductive Immediate : Index → regidx → regidx → (BitVec 64 → BitVec 64) → Prop where
  | allocate : Immediate 0 (.Regidx 2) (.Regidx 2) (· + (-16))
  | success : Immediate 16 (.Regidx 0) (.Regidx 10) (· + 0)
  | reject : Immediate 18 (.Regidx 0) (.Regidx 10) (· + 1)
  | release : Immediate 22 (.Regidx 2) (.Regidx 2) (· + 16)

theorem immediateEffect {i : Index} {src dst : regidx} {op : BitVec 64 → BitVec 64}
    (which : Immediate i src dst op) {s after : Machine} {x : BitVec 64}
    (read : (rX_bits src).run s = .ok x s) (write : (wX_bits dst (op x)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> exact execute_addi s after _ _ _ x read write

end Libp2p.ByteComparison.RISCV64
