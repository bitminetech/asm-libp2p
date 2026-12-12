import Proofs.SeenDeliveredX86_64Steps

namespace Libp2p.SeenDelivered.X86_64
open X86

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

def slice (s : Cpu) : Slice :=
  ⟨s.rip, s.mem, s.ms, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rcx,
   s.regs.rax, s.regs.rsp, s.flags.zf⟩

def checkedPC (s : Slice) (target : Val) : Slice :=
  if canonical target then {s with pc := target}
  else {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}

def opWith (delta : Val) (s : Slice) : Nat → Slice
  | 0 => {s with pc := s.pc + 4, count := s.memory.readSize .q (s.key + 8)}
  | 1 => {s with pc := s.pc + 3, key := s.memory.readSize .q s.key}
  | 2 => {s with pc := s.pc + 3, zf := decide (s.count = 0#64)}
  | 3 => if s.zf then checkedPC s (s.pc + 2 + 26) else {s with pc := s.pc + 2}
  | 4 => {s with pc := s.pc + 3, slot := (s.memory.readSize .w s.cursor).setWidth 16 |>.zeroExtend 64}
  | 5 => {s with pc := s.pc + 3, zf := decide (s.slot = s.key)}
  | 6 => if s.zf then checkedPC s (s.pc + 2 + 9) else {s with pc := s.pc + 2}
  | 7 => {s with pc := s.pc + 4, cursor := s.cursor + 2, zf := decide (s.cursor + 2 = 0#64)}
  | 8 => {s with pc := s.pc + 3, count := s.count - 1, zf := decide (s.count - 1 = 0#64)}
  | 9 => checkedPC s (s.pc + 2 + delta)
  | 10 => {s with pc := s.pc + 7, memory := s.memory.writeSize .q s.output 1}
  | 11 => checkedPC s (s.pc + 2 + 7)
  | 12 => {s with pc := s.pc + 7, memory := s.memory.writeSize .q s.output 0}
  | 13 => {s with pc := s.pc + 2, slot := 0, zf := true}
  | _ =>
    let target := s.memory.readSize .q s.stack
    if canonical target then {s with pc := target, stack := s.stack + 8}
    else {s with status := s.status.or (some (.unimplemented "non-canonical return address (#GP(0) in hardware)"))}

abbrev op := opWith loopDelta

private theorem quad_mask : Size.q.mask = BitVec.allOnes 64 := rfl

private theorem quad_mask_eq (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

private theorem halfword_mask (x : Val) :
    x &&& Size.w.mask &&& Size.d.mask = (x.setWidth 16).setWidth 64 := by
  have wordMask : Size.w.mask = (BitVec.allOnes 16).setWidth 64 := rfl
  have dwordMask : Size.d.mask = (BitVec.allOnes 32).setWidth 64 := rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [wordMask, dwordMask, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have bounded : i < 64 := hi
  by_cases used : i < 16
  · have : i < 32 := by omega
    simp [used, this, bounded]
  · simp [used]

set_option linter.unusedSimpArgs false

macro "solve_slice" : tactic => `(tactic| (
  simp [slice, stepEffectWith, opWith, checkedPC, load, branch, cmp, zero, putOutput,
      Cpu.setReg, Regs.get, Regs.set, Value.writeView, Cpu.setRip, Cpu.setRipChecked,
      Cpu.setFlags, Cpu.undefBit, Cpu.halt, Cc.eval, zf_logic, equality_flag,
      Flags.logic, Flags.add, Flags.dec, Flags.addResult, Flags.subResult, Flags.fromResult,
      quad_mask, quad_mask_eq, BitVec.and_allOnes, halfword_mask, Value.trunc, Value.zext, Value.isZero, ShellSize.X86_64.trunc_quad,
      BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)]
  all_goals
    first
    | rfl
    | (apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq])
    | (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try simp_all)))

private theorem slice_0 (s : Cpu) : slice (stepEffect s 0) = op (slice s) 0 := by
  solve_slice

private theorem slice_1 (s : Cpu) : slice (stepEffect s 1) = op (slice s) 1 := by
  solve_slice

private theorem slice_2 (s : Cpu) : slice (stepEffect s 2) = op (slice s) 2 := by
  solve_slice

private theorem slice_3 (s : Cpu) : slice (stepEffect s 3) = op (slice s) 3 := by
  solve_slice

private theorem slice_4 (s : Cpu) : slice (stepEffect s 4) = op (slice s) 4 := by
  solve_slice

private theorem slice_5 (s : Cpu) : slice (stepEffect s 5) = op (slice s) 5 := by
  solve_slice

private theorem slice_6 (s : Cpu) : slice (stepEffect s 6) = op (slice s) 6 := by
  solve_slice

private theorem slice_7 (s : Cpu) : slice (stepEffect s 7) = op (slice s) 7 := by
  solve_slice

private theorem slice_8 (s : Cpu) : slice (stepEffect s 8) = op (slice s) 8 := by
  solve_slice

private theorem slice_9_with (s : Cpu) (delta : Val) :
    slice (stepEffectWith delta s 9) = opWith delta (slice s) 9 := by
  solve_slice

private theorem slice_9 (s : Cpu) : slice (stepEffect s 9) = op (slice s) 9 :=
  slice_9_with s loopDelta

private theorem slice_10 (s : Cpu) : slice (stepEffect s 10) = op (slice s) 10 := by
  solve_slice

private theorem slice_11 (s : Cpu) : slice (stepEffect s 11) = op (slice s) 11 := by
  solve_slice

private theorem slice_12 (s : Cpu) : slice (stepEffect s 12) = op (slice s) 12 := by
  solve_slice

private theorem slice_13 (s : Cpu) : slice (stepEffect s 13) = op (slice s) 13 := by
  solve_slice

private theorem slice_14 (s : Cpu) : slice (stepEffect s 14) = op (slice s) 14 := by
  solve_slice

theorem slice_step (s : Cpu) (i : Nat) (inside : i < 15) :
    slice (stepEffect s i) = op (slice s) i := by
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
    i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact slice_0 s
  · exact slice_1 s
  · exact slice_2 s
  · exact slice_3 s
  · exact slice_4 s
  · exact slice_5 s
  · exact slice_6 s
  · exact slice_7 s
  · exact slice_8 s
  · exact slice_9 s
  · exact slice_10 s
  · exact slice_11 s
  · exact slice_12 s
  · exact slice_13 s
  · exact slice_14 s

end Libp2p.SeenDelivered.X86_64
