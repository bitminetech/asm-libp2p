import Proofs.ZeroRISCV64Memory

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

open Libp2p.Copy.RISCV64 (executeScalar)
open Discv5.RISCV64.LinuxRAM (run_bind run_pure)

private theorem execute_add (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x + y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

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

private theorem execute_andi (s after : Machine) (src dst : regidx) (imm : BitVec 12) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst (value &&& sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ANDI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, read, write, run_pure, RETIRE_SUCCESS]

inductive Binary : Index → regidx → regidx → regidx → (BitVec 64 → BitVec 64 → BitVec 64) → Prop where
  | capacity : Binary 3 (.Regidx 5) (.Regidx 6) (.Regidx 5) (· - ·)
  | formDestination : Binary 6 (.Regidx 11) (.Regidx 6) (.Regidx 11) (· + ·)

theorem binaryEffect {i : Index} {left right dst : regidx}
    {op : BitVec 64 → BitVec 64 → BitVec 64} (which : Binary i left right dst op)
    {s after : Machine} {x y : BitVec 64}
    (first : (rX_bits left).run s = .ok x s) (second : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (op x y)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> first
    | exact execute_add s after _ _ _ x y first second write
    | exact execute_sub s after _ _ _ x y first second write

inductive Immediate : Index → regidx → regidx → (BitVec 64 → BitVec 64) → Prop where
  | mask : Immediate 7 (.Regidx 6) (.Regidx 6) (· &&& 7)
  | eight : Immediate 9 (.Regidx 0) (.Regidx 5) (· + 8)
  | nextWord : Immediate 12 (.Regidx 11) (.Regidx 11) (· + 8)
  | countWord : Immediate 13 (.Regidx 7) (.Regidx 7) (· + (-8))
  | nextByte : Immediate 17 (.Regidx 11) (.Regidx 11) (· + 1)
  | countByte : Immediate 18 (.Regidx 7) (.Regidx 7) (· + (-1))
  | success : Immediate 20 (.Regidx 0) (.Regidx 10) (· + 0)
  | reject : Immediate 22 (.Regidx 0) (.Regidx 10) (· + 1)

theorem immediateEffect {i : Index} {src dst : regidx} {op : BitVec 64 → BitVec 64}
    (which : Immediate i src dst op) {s after : Machine} {x : BitVec 64}
    (read : (rX_bits src).run s = .ok x s) (write : (wX_bits dst (op x)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> first
    | exact execute_addi s after _ _ _ x read write
    | exact execute_andi s after _ _ _ x read write

end Libp2p.Zero.RISCV64
