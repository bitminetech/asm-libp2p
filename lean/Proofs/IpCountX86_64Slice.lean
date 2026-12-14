import Proofs.IpCountX86_64Steps

namespace Libp2p.IpCount.X86_64
open X86

private theorem equality_flag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

private theorem cc_phase (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .d a b f) = decide (a.setWidth 32 = b.setWidth 32) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellAddress.X86_64.dword, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  have lower (x y : Val) : (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    have hi := x.isLt
    have lo := y.isLt
    change ((2^64 - y.toNat + x.toNat) % 2^64) % 2^32 =
      (2^32 - y.toNat % 2^32 + x.toNat % 2^32) % 2^32
    omega
  rw [lower]
  constructor
  · intro zero
    have narrow := congrArg (fun x : Val => x.setWidth 32) zero
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] at narrow
    simpa [BitVec.sub_eq_iff_eq_add] using narrow
  · intro equal
    rw [equal, BitVec.sub_self]
    rfl

private theorem zf_q (f : Flags) (a b : Val) :
    (Flags.sub .q a b f).zf = decide (a = b) := equality_flag f a b

private theorem zf_d (f : Flags) (a b : Val) :
    (Flags.sub .d a b f).zf = decide (a.setWidth 32 = b.setWidth 32) := cc_phase f a b

private theorem zf_logic (f : Flags) (af : Bool) (a : Val) :
    (Flags.logic .q a af f).zf = decide (a = 0#64) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

/-- Register and memory projections used by the search control flow. -/
structure Slice where
  pc : Val
  memory : Mem
  status : Option MsErr
  state : Val
  output : Val
  cursor : Val
  count : Val
  key : Key
  total : Val
  zf : Bool

def slice (s : Cpu) : Slice :=
  ⟨s.rip, s.mem, s.ms, s.regs.rdi, s.regs.rdx, s.regs.rax, s.regs.rcx, ⟨s.regs.r8,s.regs.r10,s.regs.r11⟩, s.regs.r9, s.flags.zf⟩

def opWith (back : Val) (s : Slice) (i : Nat) : Slice :=
  match i with
  | 6 => {s with pc := s.pc + 3, zf := decide (s.count = 0#64)}
  | 7 => if s.zf then
      if canonical (s.pc + 2 + 42) then {s with pc := s.pc + 2 + 42} else
        {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}
    else {s with pc := s.pc + 2}
  | 8 => {s with pc := s.pc + 5, zf := decide ((s.memory.readSize .d (s.state + s.cursor + 4#64)).setWidth 32 = 1#32)}
  | 9 => if !s.zf then
      if canonical (s.pc + 2 + 24) then {s with pc := s.pc + 2 + 24} else
        {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}
    else {s with pc := s.pc + 2}
  | 10 => {s with pc := s.pc + 5, zf := decide (s.key.lo = s.memory.readSize .q (s.state + s.cursor + 96#64))}
  | 11 => if !s.zf then
      if canonical (s.pc + 2 + 17) then {s with pc := s.pc + 2 + 17} else
        {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}
    else {s with pc := s.pc + 2}
  | 12 => {s with pc := s.pc + 5, zf := decide (s.key.hi = s.memory.readSize .q (s.state + s.cursor + 104#64))}
  | 13 => if !s.zf then
      if canonical (s.pc + 2 + 10) then {s with pc := s.pc + 2 + 10} else
        {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}
    else {s with pc := s.pc + 2}
  | 14 => {s with pc := s.pc + 5, zf := decide (s.key.family = s.memory.readSize .q (s.state + s.cursor + 112#64))}
  | 15 => if !s.zf then
      if canonical (s.pc + 2 + 3) then {s with pc := s.pc + 2 + 3} else
        {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}
    else {s with pc := s.pc + 2}
  | 16 => {s with pc := s.pc + 3, total := s.total + 1, zf := decide (s.total + 1 = 0#64)}
  | 17 => {s with pc := s.pc + 6, cursor := s.cursor + 184, zf := decide (s.cursor + 184 = 0#64)}
  | 18 => {s with pc := s.pc + 3, count := s.count - 1, zf := decide (s.count - 1 = 0#64)}
  | 19 => if canonical (s.pc + 2 + back) then {s with pc := s.pc + 2 + back} else
      {s with status := s.status.or (some (.unimplemented "non-canonical branch target (#GP(0) in hardware)"))}
  | _ => s

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 5000 in
private theorem slice_step_with (back : Val) (s : Cpu) (i : Nat) (lo : 6 ≤ i) (hi : i ≤ 19) :
    slice (stepEffectWith back s i) = opWith back (slice s) i := by
  have sites : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [slice, stepEffectWith, opWith, branch, cmp, zero,
      zf_q, zf_d, zf_logic, ShellAddress.X86_64.dword,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      Cpu.setReg, Regs.get, Regs.set, Value.writeView, Cpu.setRip, Cpu.setRipChecked,
      Cpu.setFlags, Cpu.undefBit, Cpu.halt, Cc.eval,
      Flags.add, Flags.inc, Flags.dec, Flags.addResult, Flags.subResult, Flags.fromResult,
      Value.isZero, ShellSize.X86_64.trunc_quad]
    all_goals first
      | solve | simp [Flags.logic, Flags.fromResult, Value.isZero]
      | solve | apply Bool.eq_iff_iff.mpr; simp
      | (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

abbrev op := opWith backDelta

theorem slice_step (s : Cpu) (i : Nat) (lo : 6 ≤ i) (hi : i ≤ 19) :
    slice (stepEffect s i) = op (slice s) i :=
  slice_step_with backDelta s i lo hi

end Libp2p.IpCount.X86_64
