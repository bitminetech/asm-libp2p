import Proofs.ByteComparisonX86_64Dispatch

namespace Libp2p.ByteComparison.X86_64

open X86

theorem call_step {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 20) (target : canonical (callee base) = true) :
    ∃ t, Run base [20] s t ∧ t.rip = callee base ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp - 8#64} ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (sitePC base 21) := by
  have addr : s.rip + 5#64 + (-177#64) = callee base := pc ▸ call_target base
  obtain ⟨rip, regs, mem, status⟩ :=
    MplexHeader.X86_64.call_effect s live (-177#64) (addr ▸ target)
  have next : s.rip + 5#64 = sitePC base 21 := pc ▸ fallThrough base 5 (by decide)
  exact ⟨_, single 20 image live pc, rip.trans addr, status, regs, by exact mem.trans (congrArg _ next)⟩

private theorem return_after_pop {base : Val} {s u : Cpu} (loaded : ImageLoaded base u.mem)
    (saved : u.regs = {s.regs with rsp := s.regs.rsp + 8#64}) (mem : u.mem = s.mem)
    (live : u.ms = none) (pc : u.rip = sitePC base 22)
    (target : canonical (s.mem.readSize .q (s.regs.rsp + 8#64)) = true) :
    ∃ t, Run base [22] u t ∧ t.rip = s.mem.readSize .q (s.regs.rsp + 8#64) ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp + 8#64 + 8#64} ∧ t.mem = s.mem := by
  have word : u.mem.readSize .q u.regs.rsp = s.mem.readSize .q (s.regs.rsp + 8#64) := by rw [mem, saved]
  have canReturn : canonical (u.mem.readSize .q u.regs.rsp) = true := by rw [word]; exact target
  obtain ⟨ret, keep, stack, running⟩ :=
    VarintLength.X86_64.return_effect u live canReturn
  have finalRegs : (step ⟨.ret, 1⟩ u).regs = {s.regs with rsp := s.regs.rsp + 8#64 + 8#64} := by rw [stack, saved]; rfl
  exact ⟨_, single 22 loaded live pc, ret.trans word, running, finalRegs, keep.trans mem⟩

theorem return_step {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 21)
    (target : canonical (s.mem.readSize .q (s.regs.rsp + 8#64)) = true) :
    ∃ t, Run base [21, 22] s t ∧ t.rip = s.mem.readSize .q (s.regs.rsp + 8#64) ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp + 8#64 + 8#64} ∧ t.mem = s.mem := by
  obtain ⟨rip, regs, mem, status⟩ := leaveFrame s live
  have next := rip.trans (pc ▸ fallThrough (a := 21) (b := 22) base 4 (by decide))
  obtain ⟨t, run, facts⟩ := return_after_pop (mem ▸ image) regs mem status next target
  exact ⟨t, (single 21 image live pc).trans run, facts⟩

set_option linter.unusedSimpArgs false in
private theorem movZero (s : Cpu) (live : s.ms = none) :
    let t := step instructions[15]! s
    t.rip = s.rip + 2#64 ∧ t.ms = none ∧ t.regs = {s.regs with rax := 0} ∧ t.mem = s.mem := by
  rw [show instructions[15]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ by rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand, Flags.logic, Regs.get,
    Regs.set, Value.trunc, Size.mask, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem movOne (s : Cpu) (live : s.ms = none) :
    let t := step instructions[18]! s
    t.rip = s.rip + 5#64 ∧ t.ms = none ∧ t.regs = {s.regs with rax := 1} ∧ t.mem = s.mem := by
  rw [show instructions[18]! = ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ by rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeOperand, Regs.get, Regs.set, Value.trunc,
    Size.mask, Value.writeView]

set_option linter.unusedSimpArgs false in
private theorem storeResult (s : Cpu) (live : s.ms = none) :
    let t := step instructions[16]! s
    t.rip = s.rip + 3#64 ∧ t.ms = none ∧ t.regs = s.regs ∧
      t.mem = s.mem.writeSize .q s.regs.rcx s.regs.rax := by
  rw [show instructions[16]! = ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ by rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeMem, Cpu.setRip, Cpu.writeOperand, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask]
  rw [show s.regs.rax &&& 18446744073709551615#64 = s.regs.rax from BitVec.and_allOnes]

set_option linter.unusedSimpArgs false in
private theorem relJump (s : Cpu) (live : s.ms = none) (disp : Val)
    (target : canonical (s.rip + 2#64 + disp) = true) :
    let t := step ⟨.jmp (.rel disp), 2⟩ s
    t.rip = s.rip + 2#64 + disp ∧ t.ms = none ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setRipChecked, Cpu.setRip, target]

theorem reject_path {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 18) (target : canonical (sitePC base 21) = true) :
    ∃ t, Run base [18, 19] s t ∧ t.rip = sitePC base 21 ∧ t.ms = none ∧
      t.regs = {s.regs with rax := 1} ∧ t.mem = s.mem := by
  let u := step instructions[18]! s
  obtain ⟨ur, ul, ug, um⟩ := movOne s live
  have next : u.rip = sitePC base 19 := ur.trans (pc ▸ fallThrough base 5 (by decide))
  have atEnd : u.rip + 2#64 + 5#64 = sitePC base 21 := by rw [next]; simp only [sitePC, BitVec.add_assoc]; rfl
  have run := (single 18 image live pc).trans (single 19 (um ▸ image) ul next)
  obtain ⟨vr, vl, vg, vm⟩ := relJump u ul 5 (atEnd ▸ target)
  exact ⟨_, run, vr.trans atEnd, vl, vg.trans ug, vm.trans um⟩

theorem accept_path {base : Val} {s : Cpu} (image : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = sitePC base 15) (target : canonical (sitePC base 21) = true)
    (outImage : ImageLoaded base (s.mem.writeSize .q s.regs.rcx 0)) :
    ∃ t, Run base [15, 16, 17] s t ∧ t.rip = sitePC base 21 ∧ t.ms = none ∧
      t.regs = {s.regs with rax := 0} ∧ t.mem = s.mem.writeSize .q s.regs.rcx 0 := by
  let a := step instructions[15]! s
  let b := step instructions[16]! a
  obtain ⟨ar, al, ag, am⟩ := movZero s live
  have next : a.rip = sitePC base 16 := ar.trans (pc ▸ fallThrough base 2 (by decide))
  obtain ⟨br, bl, bg, bm⟩ := storeResult a al
  have jump : b.rip = sitePC base 17 := br.trans (next ▸ fallThrough base 3 (by decide))
  have atEnd : b.rip + 2#64 + 12#64 = sitePC base 21 := by rw [jump]; simp only [sitePC, BitVec.add_assoc]; rfl
  have future : b.mem = s.mem.writeSize .q s.regs.rcx 0 := by
    change b.mem = a.mem.writeSize .q a.regs.rcx a.regs.rax at bm
    change a.regs = _ at ag
    change a.mem = s.mem at am
    rw [bm, ag, am]
  have run := (single 15 image live pc).trans
    ((single 16 (am ▸ image) al next).trans (single 17 (future ▸ outImage) bl jump))
  obtain ⟨cr, cl, cg, cm⟩ := relJump b bl 12 (atEnd ▸ target)
  exact ⟨_, run, cr.trans atEnd, cl, cg.trans (bg.trans ag), cm.trans future⟩

end Libp2p.ByteComparison.X86_64
