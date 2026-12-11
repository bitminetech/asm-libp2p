import Proofs.ByteComparisonARM64Run

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event x5 x6 x7 clear)
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
open Libp2p.Copy.ARM64 (subtract)

theorem single {base : Address} {s t : State} (loaded : ImageLoaded base s.mem)
    (site : Site) (live : s.status = .Running) (pc : s.pc = pcAt base site)
    (effect : (program base).evalInst instructions[site.val]! s = t) :
    Run base [(s.pc, accessAt s site)] s t := by
  rw [getElem!_pos instructions site.val site.isLt] at effect
  rw [← effect]
  exact .wrapper (fetch_step loaded site pc live) (.done _)

set_option maxRecDepth 4096 in
theorem spill_frame (base : Address) (s : State)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 0xfffffffffffffff0#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 0xfffffffffffffff0#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (s.sp + 0xfffffffffffffff0#64) (s.readReg64 .x29)).write64
        (s.sp + 0xfffffffffffffff0#64 + 8#64) (s.readReg64 .lr))).writeReg64 .sp (s.sp + 0xfffffffffffffff0#64)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem set_frame (base : Address) (s : State) :
    (program base).evalInst instructions[1]! s = (s.writeReg64 .x29 s.sp).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg,
    State.writeReg, evalAddSub, AddWithCarry64]
  rfl

theorem restore_frame (base : Address) (s : State) (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[21]! s =
      (((s.writeReg64 .sp (s.sp + 16)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem return_frame (base : Address) (s : State) :
    (program base).evalInst instructions[22]! s = s.setPC (s.readReg64 .lr) := rfl

theorem branch_to_equal (base : Address) (s : State) (pc : s.pc = pcAt base 20) :
    (program base).evalInst instructions[20]! s =
      (s.writeReg64 .lr (pcAt base 21)).setPC (callee base) := by
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (-224#64)) = _
  rw [pc, call_target]
  have next : pcAt base 20 + 4#64 = pcAt base 21 := by
    simp only [pcAt, BitVec.add_assoc]
    rfl
  rw [next]

inductive LoadPair : Site → Reg → Reg → Address → Prop where
  | lengths : LoadPair 2 .x4 x5 32
  | leftDescriptor : LoadPair 5 x6 x7 0
  | rightDescriptor : LoadPair 10 x6 x7 16

theorem load_pair {site : Site} {a b : Reg} {offset : Address} (kind : LoadPair site a b offset)
    (base : Address) (s : State) (r0 : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x0 + offset + 8#64) 8 = true) :
    (program base).evalInst instructions[site.val]! s =
      ((s.writeReg64 a (s.mem.read64 (s.readReg64 .x0 + offset))).writeReg64 b
        (s.mem.read64 (s.readReg64 .x0 + offset + 8#64))).advancePC := by
  have inst : instructions[site.val]! = .ldp .W64 false a b (.Offset .x0 offset) := by
    cases kind <;> rfl
  rw [inst]
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg, r0, r1]

inductive FlagSite : Site → Reg → Reg → Reg → Prop where
  | lengths : FlagSite 3 .xzr .x4 x5
  | leftOffset : FlagSite 6 x6 x6 x7
  | leftLength : FlagSite 8 .xzr x6 .x4
  | rightOffset : FlagSite 11 x6 x6 x7
  | rightLength : FlagSite 13 .xzr x6 x5

theorem compare {site : Site} {dest lhs rhs : Reg} (kind : FlagSite site dest lhs rhs)
    (base : Address) (s : State) :
    let a := s.readReg64 lhs
    let b := s.readReg64 rhs
    (program base).evalInst instructions[site.val]! s =
      ((s.writeReg64 dest (a - b)).setPState (compareFlags a b)).advancePC := by
  have inst : instructions[site.val]! = .addSubShift .W64 .SUBS dest lhs rhs .LSL 0 := by
    cases kind <;> rfl
  rw [inst]
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64, evalAddSub,
    State.readReg, State.writeReg, subtract, compareFlags]

inductive Guard : Site → Address → Prop where
  | leftOffset : Guard 7 44
  | leftLength : Guard 9 36
  | rightOffset : Guard 12 24
  | rightLength : Guard 14 16

theorem branch_below {site : Site} {displacement : Address} (kind : Guard site displacement)
    (base : Address) (s : State) (a b : Address) (flags : s.pstate = compareFlags a b) :
    (program base).evalInst instructions[site.val]! s =
      if a.toNat < b.toNat then s.setPC (s.pc + displacement) else s.advancePC := by
  have inst : instructions[site.val]! = .bCond .CC displacement := by cases kind <;> rfl
  rw [inst]
  change (if !s.pstate.c then s.setPC (s.pc + displacement) else s.advancePC) = _
  rw [flags, compare_carry]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬b.toNat ≤ a.toNat by omega]
  · simp [h, show b.toNat ≤ a.toNat by omega]

theorem branch_equal (base : Address) (s : State) (a b : Address)
    (flags : s.pstate = compareFlags a b) :
    (program base).evalInst instructions[4]! s =
      if a = b then s.setPC (s.pc + 64) else s.advancePC := by
  change (if s.pstate.z then s.setPC (s.pc + 64) else s.advancePC) = _
  rw [flags]
  have zero : (compareFlags a b).z = (a == b) := by
    simp only [compareFlags]
    change ((AddWithCarry64 a (~~~b) true).1 == 0) = _
    rw [subtract]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have plus := congrArg (fun x : Address => x + b) h
      change a - b + b = (0#64) + b at plus
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using plus
    · rintro rfl
      exact BitVec.sub_self _
  rw [zero]
  simp

theorem write_zero (base : Address) (s : State)
    (w : s.mem.canWrite (s.readReg64 .x3) 8 = true) :
    (program base).evalInst instructions[15]! s =
      (s.setMem (s.mem.write64 (s.readReg64 .x3) 0)).advancePC := by
  change s.mem.canWrite (s.regs.read 3#5) 8 = true at w
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    AddrMode.baseReg, checkRegSPAligned, w, Memory.writeSized, State.readReg64]

end Libp2p.ByteComparison.ARM64
