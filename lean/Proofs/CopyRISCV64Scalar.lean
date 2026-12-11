import Proofs.CopyRISCV64Decode

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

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

private theorem execute_or (s after : Machine) (left right dst : regidx) (x y : BitVec 64)
    (readX : (rX_bits left).run s = .ok x s)
    (readY : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (x ||| y)).run s = .ok () after) :
    (execute_RTYPE right left dst .OR).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, readX, readY, run_pure, RETIRE_SUCCESS, write]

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

theorem siteMember (i : Index) : siteAt i ∈ sites := List.getElem_mem _

inductive Binary : Index → regidx → regidx → regidx → (BitVec 64 → BitVec 64 → BitVec 64) → Prop where
  | remainingDestination : Binary 4 (.Regidx 29) (.Regidx 6) (.Regidx 29) (· - ·)
  | gap : Binary 14 (.Regidx 6) (.Regidx 7) (.Regidx 30) (· - ·)
  | stateSource : Binary 16 (.Regidx 0) (.Regidx 12) (.Regidx 11) (· + ·)
  | remainingSource : Binary 19 (.Regidx 29) (.Regidx 7) (.Regidx 29) (· - ·)
  | formSource : Binary 21 (.Regidx 11) (.Regidx 7) (.Regidx 11) (· + ·)
  | formDestination : Binary 22 (.Regidx 12) (.Regidx 6) (.Regidx 12) (· + ·)
  | alignment : Binary 23 (.Regidx 11) (.Regidx 12) (.Regidx 29) (· ||| ·)

theorem binaryEffect {i : Index} {left right dst : regidx}
    {op : BitVec 64 → BitVec 64 → BitVec 64} (which : Binary i left right dst op)
    {s after : Machine} {x y : BitVec 64}
    (first : (rX_bits left).run s = .ok x s) (second : (rX_bits right).run s = .ok y s)
    (write : (wX_bits dst (op x y)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> first
    | exact execute_add s after _ _ _ x y first second write
    | exact execute_sub s after _ _ _ x y first second write
    | exact execute_or s after _ _ _ x y first second write

inductive Immediate : Index → regidx → regidx → (BitVec 64 → BitVec 64) → Prop where
  | modeOne : Immediate 10 (.Regidx 0) (.Regidx 30) (· + 1)
  | mask : Immediate 24 (.Regidx 29) (.Regidx 29) (· &&& 7)
  | eight : Immediate 26 (.Regidx 0) (.Regidx 29) (· + 8)
  | nextSourceWord : Immediate 30 (.Regidx 11) (.Regidx 11) (· + 8)
  | nextDestWord : Immediate 31 (.Regidx 12) (.Regidx 12) (· + 8)
  | countWord : Immediate 32 (.Regidx 5) (.Regidx 5) (· + (-8))
  | nextSourceByte : Immediate 37 (.Regidx 11) (.Regidx 11) (· + 1)
  | nextDestByte : Immediate 38 (.Regidx 12) (.Regidx 12) (· + 1)
  | countByte : Immediate 39 (.Regidx 5) (.Regidx 5) (· + (-1))
  | success : Immediate 41 (.Regidx 0) (.Regidx 10) (· + 0)
  | tooSmall : Immediate 43 (.Regidx 0) (.Regidx 10) (· + 1)
  | invalid : Immediate 45 (.Regidx 0) (.Regidx 10) (· + 2)

theorem immediateEffect {i : Index} {src dst : regidx} {op : BitVec 64 → BitVec 64}
    (which : Immediate i src dst op) {s after : Machine} {x : BitVec 64}
    (read : (rX_bits src).run s = .ok x s) (write : (wX_bits dst (op x)).run s = .ok () after) :
    (executeScalar (siteAt i).scalar).run s = .ok (.Retire_Success ()) after := by
  cases which <;> first
    | exact execute_addi s after _ _ _ x read write
    | exact execute_andi s after _ _ _ x read write

end Libp2p.Copy.RISCV64
