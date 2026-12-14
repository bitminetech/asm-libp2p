import Proofs.AppStreamX86_64Resume

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint)

variable [Placement] [Stream.X86_64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 700000

omit [Placement] [Stream.X86_64.Placement] in
theorem zeroLogic (f : Flags) (af : Bool) (a : Val) :
    (Flags.logic .q a af f).zf = decide (a = 0#64) := by
  simp only [Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

omit [Placement] [Stream.X86_64.Placement] in
theorem branchIf {base : Val} {s : Cpu} {i taken fall : Nat} {cc : Cc} {delta : Val}
    (pc : s.rip = site base i) (next : site base i + 2 = site base fall)
    (jump : site base i + 2 + delta = site base taken)
    (allowed : canonical (site base taken) = true) :
    branch s cc delta =
      s.setRip (if Cc.eval cc s.flags then site base taken else site base fall) := by
  unfold branch
  rw [pc, next, show site base fall + delta = site base taken from next ▸ jump]
  split <;> rename_i h
  · simp only [Cpu.setRipChecked, allowed, if_true]
    rfl
  · rfl

omit [Stream.X86_64.Placement] in
theorem liveDecision {base : Val} {mid : Cpu}
    (pc : (testLive mid).rip = site base 9)
    (canon : canonical (site base 15) = true) :
    effect 9 (testLive mid) = (testLive mid).setRip
      (if (restoreLive mid).regs.rax = 0#64 then site base 15 else site base 10) := by
  have cond : Cc.eval .e (testLive mid).flags = decide ((restoreLive mid).regs.rax = 0#64) := by
    change (Flags.logic .q (restoreLive mid).regs.rax (restoreLive mid).undefBit.1
      (restoreLive mid).flags).zf = _
    exact zeroLogic _ _ _
  change branch (testLive mid) .e 21#64 = _
  have next : site base 9 + 2#64 = site base 10 := by
    simp only [site, BitVec.add_assoc]
    rfl
  have jump : site base 9 + 2#64 + 21#64 = site base 15 := by
    simp only [site, BitVec.add_assoc]
    rfl
  rw [branchIf pc next jump canon, cond]
  by_cases h : (restoreLive mid).regs.rax = 0#64 <;> simp only [h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]

omit [Placement] [Stream.X86_64.Placement] in
theorem zeroSub (f : Flags) (a b : Val) :
    (Flags.sub .q a b f).zf = decide (a = b) := by
  simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]

omit [Placement] [Stream.X86_64.Placement] in
theorem testedReport (a : Val) : ((a &&& 128#64) ≠ 0#64) ↔ reported a = true := by
  unfold reported
  have mask : a &&& 128#64 = if a.getLsbD 7 then 128#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 7
    · subst i
      cases a.getLsbD 7 <;> decide
    · have no : (128#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (128 : Nat).testBit i = false
        have yes : (128 : Nat) = 2^7 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 7
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 7 <;> decide

theorem fieldInState {base : Val} {s mid : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid)
    (liveSlot : live s g ≠ 0) {field : Nat} (fits : field + 8 ≤ Stream.stride) :
    mid.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 (live s g + field)) = wordAt s (live s g + field) := by
  have geometry := (liveOffset_geometry e.valid (wordAt s) (handle s) liveSlot).2
  change live s g + Stream.stride ≤ extent at geometry
  have subset : ∀ a, Span (s.regs.rdi + BitVec.ofNat 64 (live s g + field)) 8 a →
      Span s.regs.rdi extent a := by
    rintro a ⟨i, bound, rfl⟩
    refine ⟨live s g + field + i, by omega, ?_⟩
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
  exact readAgree (midAgree e called (fun a own stack => e.stateFrame a (subset a own) stack))

omit [Stream.X86_64.Placement] in
theorem kindDecision {base : Val} {s : Cpu} (pc : (effect 10 s).rip = site base 11)
    (canon : canonical (site base 14) = true) :
    effect 11 (effect 10 s) = (effect 10 s).setRip
      (if s.mem.readSize .q (s.regs.rdi + s.regs.rax + 32) = applicationKind then
        site base 12 else site base 14) := by
  have cond : Cc.eval .ne (effect 10 s).flags =
      !decide (s.mem.readSize .q (s.regs.rdi + s.regs.rax + 32) = applicationKind) := by
    change (!(Flags.sub .q (s.mem.readSize .q (s.regs.rdi + s.regs.rax + 32)) 3 s.flags).zf) = _
    rw [zeroSub]
    rfl
  change branch (effect 10 s) .ne 11#64 = _
  have next : site base 11 + 2#64 = site base 12 := by
    simp only [site, BitVec.add_assoc]
    rfl
  have jump : site base 11 + 2#64 + 11#64 = site base 14 := by
    simp only [site, BitVec.add_assoc]
    rfl
  rw [branchIf pc next jump canon, cond]
  by_cases h : s.mem.readSize .q (s.regs.rdi + s.regs.rax + 32) = applicationKind <;>
    simp only [h, decide_true, decide_false, if_true, if_false, Bool.not_false,
      Bool.not_true, Bool.false_eq_true]

omit [Stream.X86_64.Placement] in
theorem reportDecision {base : Val} {s : Cpu} (pc : (effect 12 s).rip = site base 13)
    (canon : canonical (site base 15) = true) :
    effect 13 (effect 12 s) = (effect 12 s).setRip
      (if reported (s.mem.readSize .q (s.regs.rdi + s.regs.rax + 24)) then site base 15 else site base 14) := by
  let flags := s.mem.readSize .q (s.regs.rdi + s.regs.rax + 24)
  have cond : Cc.eval .ne (effect 12 s).flags = !decide ((flags &&& 128#64) = 0#64) := by
    change (!(Flags.logic .q (flags &&& 128#64) s.undefBit.1 s.flags).zf) = _
    rw [zeroLogic]
  change branch (effect 12 s) .ne 2#64 = _
  have next : site base 13 + 2#64 = site base 14 := by
    simp only [site, BitVec.add_assoc]
    rfl
  have jump : site base 13 + 2#64 + 2#64 = site base 15 := by
    simp only [site, BitVec.add_assoc]
    rfl
  rw [branchIf pc next jump canon, cond]
  change (effect 12 s).setRip
      (if !decide ((flags &&& 128#64) = 0#64) then site base 15 else site base 14) =
    (effect 12 s).setRip (if reported flags then site base 15 else site base 14)
  by_cases marked : reported flags = true
  · have nonzero := (testedReport flags).mpr marked
    simp only [marked, nonzero, decide_false, Bool.not_false, if_true]
  · have zero : (flags &&& 128#64) = 0#64 := by
      false_or_by_contra
      rename_i neq
      exact marked ((testedReport flags).mp neq)
    simp only [marked, zero, decide_true, Bool.not_true, Bool.false_eq_true, if_false]

end Libp2p.AppStream.X86_64
