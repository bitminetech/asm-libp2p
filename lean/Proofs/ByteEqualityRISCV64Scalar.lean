import Proofs.ByteEqualityRISCV64Fetch

namespace Libp2p.ByteEquality.RISCV64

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

private theorem execute_xor (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ^^^ y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .XOR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

private theorem execute_or (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x ||| y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .OR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

inductive Binary : Index → regidx → regidx → regidx → (BitVec 64 → BitVec 64 → BitVec 64) → Prop where
  | leftCapacity : Binary 3 (.Regidx 5) (.Regidx 6) (.Regidx 5) (· - ·)
  | leftAddress : Binary 6 (.Regidx 11) (.Regidx 6) (.Regidx 11) (· + ·)
  | rightCapacity : Binary 10 (.Regidx 5) (.Regidx 6) (.Regidx 5) (· - ·)
  | rightAddress : Binary 12 (.Regidx 12) (.Regidx 6) (.Regidx 12) (· + ·)
  | difference : Binary 19 (.Regidx 5) (.Regidx 6) (.Regidx 5) (· ^^^ ·)
  | accumulate : Binary 20 (.Regidx 28) (.Regidx 5) (.Regidx 28) (· ||| ·)

theorem binaryEffect {i : Index} {left right dst : regidx}
    {op : BitVec 64 → BitVec 64 → BitVec 64} (which : Binary i left right dst op)
    {s after : Machine} {x y : BitVec 64}
    (first : (rX_bits left).run s = .ok x s) (second : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (op x y)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> first
    | exact execute_add s after _ _ _ x y first second write
    | exact execute_sub s after _ _ _ x y first second write
    | exact execute_xor s after _ _ _ x y first second write
    | exact execute_or s after _ _ _ x y first second write

inductive Immediate : Index → regidx → regidx → (BitVec 64 → BitVec 64) → Prop where
  | initLeft : Immediate 13 (.Regidx 0) (.Regidx 5) (· + (0))
  | initRight : Immediate 14 (.Regidx 0) (.Regidx 6) (· + (0))
  | initDifference : Immediate 15 (.Regidx 0) (.Regidx 28) (· + (0))
  | nextLeft : Immediate 21 (.Regidx 11) (.Regidx 11) (· + (1))
  | nextRight : Immediate 22 (.Regidx 12) (.Regidx 12) (· + (1))
  | decrement : Immediate 23 (.Regidx 7) (.Regidx 7) (· + (-1))
  | clearLeft : Immediate 27 (.Regidx 0) (.Regidx 5) (· + (0))
  | clearRight : Immediate 28 (.Regidx 0) (.Regidx 6) (· + (0))
  | clearDifference : Immediate 29 (.Regidx 0) (.Regidx 28) (· + (0))
  | success : Immediate 30 (.Regidx 0) (.Regidx 10) (· + (0))
  | reject : Immediate 32 (.Regidx 0) (.Regidx 10) (· + (1))

theorem immediateEffect {i : Index} {src dst : regidx} {op : BitVec 64 → BitVec 64}
    (which : Immediate i src dst op) {s after : Machine} {x : BitVec 64}
    (read : (rX_bits src).run s = .ok x s) (write : (wX_bits dst (op x)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> exact execute_addi s after _ _ _ x read write

theorem resultEffect {s after : Machine} {x : BitVec 64}
    (read : (rX_bits (.Regidx 28)).run s = .ok x s)
    (write : (wX_bits (.Regidx 28) (if x = 0 then 1 else 0)).run s = .ok () after) :
    (executeScalar (siteAt 25).scalar).run s = .ok (.Retire_Success ()) after := by
  change (execute_ITYPE 1 (.Regidx 28) (.Regidx 28) .SLTIU).run s = _
  have limit : (sign_extend (m := 64) (1 : BitVec 12)) = 1#64 := rfl
  have compare : zopz0zI_u x (sign_extend (m := 64) (1 : BitVec 12)) = decide (x = 0) := by
    rw [limit]
    simp only [zopz0zI_u, Sail.BitVec.toNatInt]
    change decide (Int.ofNat x.toNat < Int.ofNat 1) = decide (x = 0)
    congr 1
    exact propext ⟨fun small => BitVec.eq_of_toNat_eq (by have h := Int.ofNat_lt.mp small; simp; omega),
      fun zero => by simp [zero]⟩
  simp only [execute_ITYPE, run_bind, read, run_pure, RETIRE_SUCCESS, compare]
  by_cases zero : x = 0
  · have one : zero_extend (m := 64) (bool_to_bit true) = 1#64 := rfl
    rw [if_pos zero] at write
    rw [decide_eq_true zero, one]
    erw [write]
  · have nil : zero_extend (m := 64) (bool_to_bit false) = 0#64 := rfl
    rw [if_neg zero] at write
    rw [decide_eq_false zero, nil]
    erw [write]

end Libp2p.ByteEquality.RISCV64
