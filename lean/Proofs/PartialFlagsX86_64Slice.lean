import Proofs.PartialFlagsX86_64Steps

namespace Libp2p.PartialFlags.X86_64
open X86
open Libp2p.SeenDelivered.X86_64 (load cmp branch zero)

private theorem equality_flag (f : Flags) (a b : Val) :
    (Flags.sub .q a b f).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

private theorem zf_logic (f : Flags) (af : Bool) (a : Val) :
    (Flags.logic .q a af f).zf = decide (a = 0#64) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

/-- Native execution projections needed by the first-match loop. -/
structure Slice where
  pc : Val
  memory : Mem
  status : Option MsErr
  key : Val
  cursor : Val
  output : Val
  count : Val
  slot : Val
  stack : Val
  zf : Bool
  oracle : Oracle

def slice (s : Cpu) : Slice :=
  ⟨s.rip, s.mem, s.ms, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rcx,
   s.regs.rax, s.regs.rsp, s.flags.zf, s.oracle⟩

def checkedPC (s : Slice) (target : Val) : Slice :=
  if canonical target then {s with pc := target}
  else {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}

def multiplySlice (s : Slice) (len : Val) : Slice :=
  { s with pc := s.pc + len, zf := s.oracle.bits (s.oracle.cursor + 1), oracle := { s.oracle with cursor := s.oracle.cursor + 4 } }

def op (s : Slice) : Nat → Slice
  | 0 => {s with pc := s.pc + 2, slot := 0, zf := true, oracle := {s.oracle with cursor := s.oracle.cursor + 1}}
  | 1 => {s with pc := s.pc + 8, zf := decide (s.memory.readSize .q (s.key + 1216#64) = 0#64)}
  | 2 => if s.zf then checkedPC s (s.pc + 2 + 66) else {s with pc := s.pc + 2}
  | 3 => {s with pc := s.pc + 3, slot := s.memory.readSize .q s.cursor}
  | 4 => {multiplySlice s 7 with count := s.slot * 184#64}
  | 5 =>
    let result := s.count + s.memory.readSize .q (s.key + 1328#64)
    {s with pc := s.pc + 7, count := result, zf := decide (result = 0#64)}
  | 6 =>
    {s with pc := s.pc + 9, zf := decide ((s.memory.readSize .q (s.key + s.count + 72#64) &&& 64#64) = 0#64), oracle := {s.oracle with cursor := s.oracle.cursor + 1}}
  | 7 => if s.zf then checkedPC s (s.pc + 2 + 36) else {s with pc := s.pc + 2}
  | 8 => {multiplySlice s 8 with slot := s.slot * s.memory.readSize .q (s.key + 1352#64)}
  | 9 =>
    let result := s.slot + s.memory.readSize .q (s.cursor + 8#64)
    {s with pc := s.pc + 4, slot := result, zf := decide (result = 0#64)}
  | 10 => {multiplySlice s 4 with slot := s.slot * 64#64}
  | 11 =>
    let result := s.slot + s.memory.readSize .q (s.key + 1360#64)
    {s with pc := s.pc + 7, slot := result, zf := decide (result = 0#64)}
  | 12 => {s with pc := s.pc + 4, slot := s.memory.readSize .q (s.key + s.slot)}
  | 13 =>
    let result := s.slot >>> (3 : Nat)
    {s with pc := s.pc + 4, slot := result, zf := decide (result = 0#64), oracle := {s.oracle with cursor := s.oracle.cursor + 3}}
  | 14 =>
    let result := s.slot &&& 3#64
    {s with pc := s.pc + 3, slot := result, zf := decide (result = 0#64), oracle := {s.oracle with cursor := s.oracle.cursor + 1}}
  | 15 => checkedPC s (s.pc + 2 + 2)
  | 16 | 18 =>
    {s with pc := s.pc + 2, slot := 0, zf := true, oracle := {s.oracle with cursor := s.oracle.cursor + 1}}
  | 17 => {s with pc := s.pc + 3, memory := s.memory.writeSize .q s.output s.slot}
  | _ =>
    let target := s.memory.readSize .q s.stack
    if canonical target then {s with pc := target, stack := s.stack + 8}
    else {s with status := s.status.or (some (.unimplemented "non-canonical return address (#GP(0) in hardware)"))}

private theorem quad_mask : Size.q.mask = BitVec.allOnes 64 := rfl

private theorem quad_mask_eq (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

private theorem mask32 (w : Val) : (w &&& 4294967295#64) &&& 3#64 = w &&& 3#64 := by
  rw [BitVec.and_assoc]
  rfl

private theorem mask32out (w : Val) : (w &&& 3#64) &&& 4294967295#64 = w &&& 3#64 := by
  rw [BitVec.and_assoc]
  rfl

private theorem beq_as_decide (x y : Val) : (x == y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]

private theorem slice_checked (s : Cpu) (target : Val) :
    slice (s.setRipChecked target) = checkedPC (slice s) target := by
  unfold Cpu.setRipChecked checkedPC
  by_cases isCanonical : canonical target = true
  · simp [isCanonical]
    rfl
  · simp [isCanonical]
    cases live : s.ms <;> simp [Cpu.halt, slice, live]

private theorem slice_branch (s : Cpu) (delta : Val) :
    slice (branch s .e delta) =
      if s.flags.zf then checkedPC (slice s) (s.rip + 2#64 + delta)
      else {(slice s) with pc := s.rip + 2#64} := by
  unfold branch
  simp only [Cc.eval]
  split
  · exact slice_checked s _
  · rfl

private theorem slice_return (s : Cpu) :
    slice (stepEffect s 19) = op (slice s) 19 := by
  unfold stepEffect op
  by_cases target : canonical (s.mem.readSize .q s.regs.rsp) = true
  · simp [slice, target, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  · simp [slice, target]
    cases live : s.ms <;> simp [Cpu.halt, live]

private theorem shiftedZF (flags : Flags) (w : Val) (cf ofl af : Bool) :
    (Flags.shiftFlags .shr .q w (w >>> (3 : Nat)) 3 cf ofl af flags).zf =
      decide ((w >>> (3 : Nat)) = 0#64) := by
  change (Flags.fromResult .q (w >>> (3 : Nat)) flags).zf = _
  simp [Flags.fromResult, Value.isZero, beq_as_decide]

set_option linter.unusedSimpArgs false

theorem slice_step (s : Cpu) (i : Nat) (inside : i < 20) :
    slice (stepEffect s i) = op (slice s) i := by
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try first | exact slice_branch s _ | exact slice_checked s _ | exact slice_return s
  all_goals
    simp [slice, stepEffect, op, load, cmp, zero, add, test, shr, mask,
      multiplySlice, ShellSize.X86_64.multiplied, Cpu.setReg, Regs.get, Regs.set, Value.writeView,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      zf_logic, equality_flag, Flags.logic, Flags.add, Flags.addResult, Flags.subResult,
      Flags.mulFlags, shiftedZF, Flags.fromResult, Value.trunc, Value.isZero,
      quad_mask, quad_mask_eq, BitVec.and_allOnes, mask32, mask32out, Size.mask, Nat.add_assoc, beq_as_decide, slice_checked, slice_branch]
    try (split <;> rfl)
    try rfl
    try (apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq])
    try (simp [beq_iff_eq, mask32out, mask32])

end Libp2p.PartialFlags.X86_64
