import Models.VarintPutX86_64
import Proofs.VarintPut

namespace Libp2p.VarintPut.X86_64
open X86

private theorem and_full (v : BitVec 64) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem load_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩ s
    after.regs = { s.regs with rdx := s.mem.readSize .q s.regs.rdi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView]

set_option linter.unusedSimpArgs false in
theorem compare_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
    after.regs = s.regs ∧ after.rip = s.rip + 7#64 ∧ after.mem = s.mem ∧ after.ms = none ∧
    after.flags.cf = decide (s.regs.rdx.toNat < 128) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF, Flags.fromResult,
    Value.uval, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem branch_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 20#64) = true) :
    let after := step ⟨.jcc .b 18, 2⟩ s
    after.rip = (if s.flags.cf then s.rip + 20#64 else s.rip + 2#64) ∧
    after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  cases h : s.flags.cf <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRip, Cpu.setRipChecked,
      Cc.eval, BitVec.add_assoc, h, target]

set_option linter.unusedSimpArgs false in
theorem jump_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 18446744073709551591#64) = true) :
    let after := step ⟨.jmp (.rel (-27)), 2⟩ s
    after.rip = s.rip + 18446744073709551591#64 ∧ after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRip, Cpu.setRipChecked,
    BitVec.sub_eq_add_neg, BitVec.add_assoc, target]

set_option linter.unusedSimpArgs false in
theorem zero_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    after.regs = { s.regs with rax := 0 } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Flags.logic, Flags.fromResult, Value.writeView, Value.trunc, Size.mask]

theorem shift_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ s
    after.regs = { s.regs with rdx := s.regs.rdx >>> 7 } ∧
    after.rip = s.rip + 4#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Regs.get,
    Value.trunc, Size.mask, and_full, Flags.shiftCount, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]

theorem increment_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.un .inc .q (.reg .rcx), 3⟩ s
    after.regs = { s.regs with rcx := s.regs.rcx + 1 } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Flags.addResult, Value.writeView,
    Value.trunc, Size.mask, and_full]

theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rcx), 3⟩ s
    after.mem = s.mem.writeSize .q s.regs.rsi s.regs.rcx ∧
    after.rip = s.rip + 3#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, and_full]

theorem return_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let after := step ⟨.ret, 1⟩ s
    after.rip = s.mem.readSize .q s.regs.rsp ∧ after.mem = s.mem ∧
    after.regs = { s.regs with rsp := s.regs.rsp + 8 } ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    target, Value.writeView]


set_option linter.unusedSimpArgs false in
/-- Clear one output word at an eight-bit displacement. -/
theorem clear_effect (s : Cpu) (running : s.ms = none) (d : BitVec 64) :
    let after := step ⟨.mov .q (.mem {base := some .rsi, disp := d}) (.imm 0), 8⟩ s
    after.mem = s.mem.writeSize .q (s.regs.rsi + d) 0 ∧
    after.rip = s.rip + 8#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
/-- Set the output cursor immediately after the length field. -/
theorem cursor_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩ s
    after.regs = { s.regs with rcx := s.regs.rsi + 8 } ∧
    after.rip = s.rip + 4#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView]

set_option linter.unusedSimpArgs false in
/-- Copy the low 32 bits before setting the continuation bit. -/
theorem copy_low_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩ s
    after.regs = { s.regs with rax := Value.trunc .d s.regs.rdx } ∧
    after.rip = s.rip + 2#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView,
    Value.trunc, Size.mask, BitVec.and_assoc]

set_option linter.unusedSimpArgs false in
/-- Write the selected register's low byte at the cursor. -/
theorem byte_store_effect (s : Cpu) (running : s.ms = none) (src : GPR) :
    let after := step ⟨.mov .b (.mem {base := some .rcx}) (.reg src), 2⟩ s
    after.mem = s.mem.writeSize .b s.regs.rcx (s.getReg .b src) ∧
    after.rip = s.rip + 2#64 ∧ after.regs = s.regs ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset]

set_option linter.unusedSimpArgs false in
/-- Set the continuation bit in the low 32-bit value. -/
theorem or_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩ s
    after.regs = { s.regs with rax := Value.trunc .d (s.regs.rax ||| 128#64) } ∧
    after.rip = s.rip + 5#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Flags.logic, Flags.fromResult, Value.writeView, Value.trunc, Size.mask, BitVec.and_assoc,
    BitVec.and_or_distrib_right, BitVec.and_assoc]

set_option linter.unusedSimpArgs false in
/-- Subtract the output base from the cursor. -/
theorem subtract_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩ s
    after.regs = { s.regs with rcx := s.regs.rcx - s.regs.rsi } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full, Flags.subResult]

set_option linter.unusedSimpArgs false in
/-- Remove the length-field width from the cursor distance. -/
theorem subtract_prefix_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩ s
    after.regs = { s.regs with rcx := s.regs.rcx - 8#64 } ∧
    after.rip = s.rip + 4#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full, Flags.subResult]

/-- The two value instructions prepare the continued byte. -/
theorem prepare_continued_effect (s : Cpu) (running : s.ms = none) :
    let first := step ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩ s
    let after := step ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩ first
    after.regs = { s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rdx ||| 128#64) } ∧
    after.rip = s.rip + 7#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  have copied := copy_low_effect s running
  have ored := or_effect _ copied.2.2.2
  dsimp only at copied ored ⊢
  rw [ored.1, copied.1, ored.2.1, copied.2.1, ored.2.2.1, copied.2.2.1, ored.2.2.2]
  simp [BitVec.add_assoc]

/-- The two 32-bit operations preserve precisely the byte stored by varint encoding. -/
theorem prepared_low_byte (v : BitVec 64) :
    Value.trunc .b (Value.trunc .d (Value.trunc .d v ||| 128#64)) =
      Value.trunc .b (v ||| 128#64) := by
  simp [Value.trunc, Size.mask, BitVec.and_or_distrib_right, BitVec.and_assoc]

/-- The eight-instruction continuing loop, from compare to the backward jump. -/
def iteration (s : Cpu) : Cpu :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩, ⟨.jcc .b 18, 2⟩,
   ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩, ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩,
   ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩, ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩, ⟨.jmp (.rel (-27)), 2⟩].foldl
     (fun state instruction => step instruction state) s

theorem iteration_effect (s : Cpu) (running : s.ms = none)
    (continued : 128 ≤ s.regs.rdx.toNat)
    (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 27#64) = true) :
    let t := iteration s
    t.regs = { s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rdx ||| 128#64), rcx := s.regs.rcx + 1, rdx := s.regs.rdx >>> 7 } ∧
    t.rip = s.rip ∧ t.mem = s.mem.writeSize .b s.regs.rcx (Value.trunc .b (s.regs.rdx ||| 128#64)) ∧
    t.ms = none := by
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 20#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagFalse : a.flags.cf = false := by simp [compared.2.2.2.2, show ¬ s.regs.rdx.toNat < 128 by omega]
  simp only [flagFalse, Bool.false_eq_true, if_false] at branch
  let b := step ⟨.jcc .b 18, 2⟩ a
  change b.rip = a.rip + 2#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have prepared := prepare_continued_effect b branch.2.2.2
  let c := step ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩
    (step ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩ b)
  change c.regs = { b.regs with rax := Value.trunc .d (Value.trunc .d b.regs.rdx ||| 128#64) } ∧
    c.rip = b.rip + 7#64 ∧ c.mem = b.mem ∧ c.ms = none at prepared
  have stored := byte_store_effect c prepared.2.2.2 .rax
  let d := step ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩ c
  change d.mem = c.mem.writeSize .b c.regs.rcx (c.getReg .b .rax) ∧
    d.rip = c.rip + 2#64 ∧ d.regs = c.regs ∧ d.ms = none at stored
  have incremented := increment_effect d stored.2.2.2
  let e := step ⟨.un .inc .q (.reg .rcx), 3⟩ d
  change e.regs = { d.regs with rcx := d.regs.rcx + 1 } ∧ e.rip = d.rip + 3#64 ∧
    e.mem = d.mem ∧ e.ms = none at incremented
  have shifted := shift_effect e incremented.2.2.2
  let f := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ e
  change f.regs = { e.regs with rdx := e.regs.rdx >>> 7 } ∧ f.rip = e.rip + 4#64 ∧
    f.mem = e.mem ∧ f.ms = none at shifted
  have back : f.rip + 18446744073709551591#64 = s.rip := by
    rw [shifted.2.1, incremented.2.1, stored.2.1, prepared.2.1, branch.1, compared.2.1]
    simp [BitVec.add_assoc]
  have validBack : canonical (f.rip + 18446744073709551591#64) = true := by simpa [back] using loopTarget
  have jumped := jump_effect f shifted.2.2.2 validBack
  change (step ⟨.jmp (.rel (-27)), 2⟩ f).regs = _ ∧ _
  rw [jumped.2.1, shifted.1, incremented.1, stored.2.2.1, prepared.1, branch.2.1, compared.1,
      jumped.1, back, jumped.2.2.1, shifted.2.2.1, incremented.2.2.1, stored.1,
      prepared.2.2.1, branch.2.2.1, compared.2.2.1, jumped.2.2.2]
  simp [Cpu.getReg, Regs.get, prepared.1, branch.2.1, compared.1, prepared_low_byte]

/-- The terminal path stores the final byte and length before returning. -/
def finish (s : Cpu) : Cpu :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩, ⟨.jcc .b 18, 2⟩,
   ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩, ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩, ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.ret, 1⟩].foldl
     (fun state instruction => step instruction state) s

set_option linter.unusedSimpArgs false in
theorem finish_effect (s : Cpu) (running : s.ms = none) (doneValue : s.regs.rdx.toNat < 128)
    (exitTarget : canonical (s.rip + 27#64) = true)
    (returnTarget : canonical (((s.mem.writeSize .b s.regs.rcx (Value.trunc .b s.regs.rdx)).writeSize .q
      s.regs.rsi (s.regs.rcx + 1 - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true) :
    let t := finish s
    let memory := (s.mem.writeSize .b s.regs.rcx (Value.trunc .b s.regs.rdx)).writeSize .q
      s.regs.rsi (s.regs.rcx + 1 - s.regs.rsi - 8)
    t.mem = memory ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = memory.readSize .q s.regs.rsp ∧ t.ms = none := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have validBranch : canonical (a.rip + 20#64) = true := by simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 validBranch
  have flagTrue : a.flags.cf = true := by simp [compared.2.2.2.2, doneValue]
  simp only [flagTrue, if_true] at branch
  let b := step ⟨.jcc .b 18, 2⟩ a
  change b.rip = a.rip + 20#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  let c := step ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩ b
  have storedByte := byte_store_effect b branch.2.2.2 .rdx
  change c.mem = b.mem.writeSize .b b.regs.rcx (b.getReg .b .rdx) ∧ c.rip = b.rip + 2#64 ∧
    c.regs = b.regs ∧ c.ms = none at storedByte
  let d := step ⟨.un .inc .q (.reg .rcx), 3⟩ c
  have inc := increment_effect c storedByte.2.2.2
  change d.regs = {c.regs with rcx := c.regs.rcx + 1} ∧ d.rip = c.rip + 3#64 ∧
    d.mem = c.mem ∧ d.ms = none at inc
  let e := step ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩ d
  have sub := subtract_effect d inc.2.2.2
  change e.regs = {d.regs with rcx := d.regs.rcx - d.regs.rsi} ∧ e.rip = d.rip + 3#64 ∧
    e.mem = d.mem ∧ e.ms = none at sub
  let f := step ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩ e
  have pref :=  subtract_prefix_effect e sub.2.2.2
  change f.regs = {e.regs with rcx := e.regs.rcx - 8#64} ∧ f.rip = e.rip + 4#64 ∧
    f.mem = e.mem ∧ f.ms = none at pref
  let g := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩ f
  have storedLength := store_effect f pref.2.2.2
  change g.mem = f.mem.writeSize .q f.regs.rsi f.regs.rcx ∧ g.rip = f.rip + 3#64 ∧
    g.regs = f.regs ∧ g.ms = none at storedLength
  let h := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ g
  have zero := zero_effect g storedLength.2.2.2
  change h.regs = {g.regs with rax := 0} ∧ h.rip = g.rip + 2#64 ∧ h.mem = g.mem ∧ h.ms = none at zero
  have returnValid : canonical (h.mem.readSize .q h.regs.rsp) = true := by
    simpa [zero.2.2.1, zero.1, storedLength.1, storedLength.2.2.1, pref.1, pref.2.2.1,
      sub.1, sub.2.2.1, inc.1, inc.2.2.1, storedByte.1, storedByte.2.2.1,
      branch.2.1, branch.2.2.1, compared.1, compared.2.2.1, Cpu.getReg, Regs.get] using returnTarget
  have returned := return_effect h zero.2.2.2 returnValid
  change (step ⟨.ret, 1⟩ h).rip = _ ∧ _ at returned
  rw [returned.2.1, returned.1, returned.2.2.1, returned.2.2.2,
      zero.2.2.1, zero.1, storedLength.1, storedLength.2.2.1, pref.1, pref.2.2.1,
      sub.1, sub.2.2.1, inc.1, inc.2.2.1, storedByte.1, storedByte.2.2.1,
      branch.2.1, branch.2.2.1, compared.1, compared.2.2.1]
  simp [Cpu.getReg, Regs.get, zero.1, storedLength.2.2.1, pref.1, sub.1, inc.1,
    storedByte.2.2.1, branch.2.1, compared.1]

/-- Preserve every general register except the three scratch registers and stack pointer. -/
def preservedRegs (r : Regs) : Regs := {r with rax := 0, rcx := 0, rdx := 0, rsp := 0}

theorem finish_preserved (s : Cpu) (running : s.ms = none) (doneValue : s.regs.rdx.toNat < 128)
    (exitTarget : canonical (s.rip + 27#64) = true)
    (returnTarget : canonical (((s.mem.writeSize .b s.regs.rcx (Value.trunc .b s.regs.rdx)).writeSize .q
      s.regs.rsi (s.regs.rcx + 1 - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true) :
    preservedRegs (finish s).regs = preservedRegs s.regs := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have validBranch : canonical (a.rip + 20#64) = true := by simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 validBranch
  have flagTrue : a.flags.cf = true := by simp [compared.2.2.2.2, doneValue]
  simp only [flagTrue, if_true] at branch
  let b := step ⟨.jcc .b 18, 2⟩ a
  change b.rip = a.rip + 20#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  let c := step ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩ b
  have storedByte := byte_store_effect b branch.2.2.2 .rdx
  change c.mem = b.mem.writeSize .b b.regs.rcx (b.getReg .b .rdx) ∧ c.rip = b.rip + 2#64 ∧
    c.regs = b.regs ∧ c.ms = none at storedByte
  let d := step ⟨.un .inc .q (.reg .rcx), 3⟩ c
  have inc := increment_effect c storedByte.2.2.2
  change d.regs = {c.regs with rcx := c.regs.rcx + 1} ∧ d.rip = c.rip + 3#64 ∧
    d.mem = c.mem ∧ d.ms = none at inc
  let e := step ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩ d
  have sub := subtract_effect d inc.2.2.2
  change e.regs = {d.regs with rcx := d.regs.rcx - d.regs.rsi} ∧ e.rip = d.rip + 3#64 ∧
    e.mem = d.mem ∧ e.ms = none at sub
  let f := step ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩ e
  have pref :=  subtract_prefix_effect e sub.2.2.2
  change f.regs = {e.regs with rcx := e.regs.rcx - 8#64} ∧ f.rip = e.rip + 4#64 ∧
    f.mem = e.mem ∧ f.ms = none at pref
  let g := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩ f
  have storedLength := store_effect f pref.2.2.2
  change g.mem = f.mem.writeSize .q f.regs.rsi f.regs.rcx ∧ g.rip = f.rip + 3#64 ∧
    g.regs = f.regs ∧ g.ms = none at storedLength
  let h := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ g
  have zero := zero_effect g storedLength.2.2.2
  change h.regs = {g.regs with rax := 0} ∧ h.rip = g.rip + 2#64 ∧ h.mem = g.mem ∧ h.ms = none at zero
  have returnValid : canonical (h.mem.readSize .q h.regs.rsp) = true := by
    simpa [zero.2.2.1, zero.1, storedLength.1, storedLength.2.2.1, pref.1, pref.2.2.1,
      sub.1, sub.2.2.1, inc.1, inc.2.2.1, storedByte.1, storedByte.2.2.1,
      branch.2.1, branch.2.2.1, compared.1, compared.2.2.1, Cpu.getReg, Regs.get] using returnTarget
  have returned := return_effect h zero.2.2.2 returnValid
  change (step ⟨.ret, 1⟩ h).rip = _ ∧ _ at returned
  rw [returned.2.2.1, zero.1, storedLength.2.2.1, pref.1, sub.1, inc.1,
      storedByte.2.2.1, branch.2.1, compared.1]
  rfl

/-- Sequential bytes written by the varint loop. -/
def writeBytes (memory : Mem) (address : BitVec 64) : List (BitVec 8) → Mem
  | [] => memory
  | byte :: rest => writeBytes (memory.write address byte) (address + 1#64) rest

theorem write_byte (memory : Mem) (address value : BitVec 64) :
    memory.writeSize .b address (Value.trunc .b value) = memory.write address (value.truncate 8) := by
  simp [Mem.writeSize, Mem.writeN, Size.bytes, Value.trunc, Size.mask,
    BitVec.truncate_eq_setWidth, BitVec.setWidth_and]
  have mask : ∀ x : BitVec 8, x &&& 255#8 = x := by decide +kernel
  exact congrArg (memory.write address) (mask (value.setWidth 8))

/-- Bounded execution of the decoded loop, with nine continuation slots for u64. -/
def executeLoop : Nat → Cpu → Cpu
  | 0, s => finish s
  | fuel + 1, s => if s.regs.rdx.toNat < 128 then finish s else executeLoop fuel (iteration s)

set_option maxHeartbeats 600000 in
set_option linter.unusedSimpArgs false in
theorem executeLoop_effect (fuel : Nat) (s : Cpu)
    (running : s.ms = none) (enough : (s.regs.rdx >>> (7 * fuel)).toNat < 128)
    (loopTarget : canonical s.rip = true) (exitTarget : canonical (s.rip + 27#64) = true)
    (returnTarget :
      let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) s.regs.rdx
      canonical (((writeBytes s.mem s.regs.rcx bytes).writeSize .q s.regs.rsi
        (s.regs.rcx + BitVec.ofNat 64 bytes.length - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true) :
    let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) s.regs.rdx
    let memory := (writeBytes s.mem s.regs.rcx bytes).writeSize .q s.regs.rsi
      (s.regs.rcx + BitVec.ofNat 64 bytes.length - s.regs.rsi - 8)
    let t := executeLoop fuel s
    t.mem = memory ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.rip = memory.readSize .q s.regs.rsp ∧ t.ms = none := by
  induction fuel generalizing s with
  | zero =>
    have last : s.regs.rdx.toNat < 128 := by simpa using enough
    have valid : canonical (((s.mem.writeSize .b s.regs.rcx (Value.trunc .b s.regs.rdx)).writeSize .q
      s.regs.rsi (s.regs.rcx + 1 - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true := by
      simpa [Libp2p.VarintPut.machineBytes, last, writeBytes, write_byte] using returnTarget
    simpa [executeLoop, Libp2p.VarintPut.machineBytes, last, writeBytes, write_byte] using
      finish_effect s running last exitTarget valid
  | succ fuel ih =>
    by_cases last : s.regs.rdx.toNat < 128
    · have valid : canonical (((s.mem.writeSize .b s.regs.rcx (Value.trunc .b s.regs.rdx)).writeSize .q
        s.regs.rsi (s.regs.rcx + 1 - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true := by
        simpa [Libp2p.VarintPut.machineBytes, last, writeBytes, write_byte] using returnTarget
      simpa [executeLoop, Libp2p.VarintPut.machineBytes, last, writeBytes, write_byte] using
        finish_effect s running last exitTarget valid
    · have more : 128 ≤ s.regs.rdx.toNat := by omega
      generalize hm : iteration s = mid
      have effect := iteration_effect s running more loopTarget exitTarget
      rw [hm] at effect
      obtain ⟨regs, pc, mem, status⟩ := effect
      have enough' : (mid.regs.rdx >>> (7 * fuel)).toNat < 128 := by
        rw [regs, ← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have loop' : canonical mid.rip = true := by rwa [pc]
      have exit' : canonical (mid.rip + 27#64) = true := by rwa [pc]
      have target' :
          let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) mid.regs.rdx
          canonical (((writeBytes mid.mem mid.regs.rcx bytes).writeSize .q mid.regs.rsi
            (mid.regs.rcx + BitVec.ofNat 64 bytes.length - mid.regs.rsi - 8)).readSize .q mid.regs.rsp) = true := by
        simp only [regs, mem, write_byte]
        simpa [Libp2p.VarintPut.machineBytes, last, writeBytes, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_comm] using returnTarget
      have result := ih mid status enough' loop' exit' target'
      rw [regs, mem] at result
      simp only [executeLoop, last, if_false, Libp2p.VarintPut.machineBytes, List.length_cons, writeBytes]
      rw [hm]
      have count (n : Nat) : s.regs.rcx + BitVec.ofNat 64 (n + 1) =
          s.regs.rcx + 1 + BitVec.ofNat 64 n := by
        simp only [BitVec.ofNat_add]
        rw [BitVec.add_comm (BitVec.ofNat 64 n), ← BitVec.add_assoc]
        rfl
      rw [count]
      simp only [write_byte, Libp2p.VarintPut.machineBytes] at result
      simp only [BitVec.add_zero, count]
      exact result

set_option maxHeartbeats 600000 in
/-- The bounded loop preserves every non-scratch general register. -/
theorem executeLoop_preserved (fuel : Nat) (s : Cpu)
    (running : s.ms = none) (enough : (s.regs.rdx >>> (7 * fuel)).toNat < 128)
    (loopTarget : canonical s.rip = true) (exitTarget : canonical (s.rip + 27#64) = true)
    (returnTarget :
      let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) s.regs.rdx
      canonical (((writeBytes s.mem s.regs.rcx bytes).writeSize .q s.regs.rsi
        (s.regs.rcx + BitVec.ofNat 64 bytes.length - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true) :
    preservedRegs (executeLoop fuel s).regs = preservedRegs s.regs := by
  induction fuel generalizing s with
  | zero =>
    have last : s.regs.rdx.toNat < 128 := by simpa using enough
    have valid : canonical (((s.mem.writeSize .b s.regs.rcx (Value.trunc .b s.regs.rdx)).writeSize .q
      s.regs.rsi (s.regs.rcx + 1 - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true := by
      simpa [Libp2p.VarintPut.machineBytes, last, writeBytes, write_byte] using returnTarget
    simpa [executeLoop] using
      finish_preserved s running last exitTarget valid
  | succ fuel ih =>
    by_cases last : s.regs.rdx.toNat < 128
    · have valid : canonical (((s.mem.writeSize .b s.regs.rcx (Value.trunc .b s.regs.rdx)).writeSize .q
        s.regs.rsi (s.regs.rcx + 1 - s.regs.rsi - 8)).readSize .q s.regs.rsp) = true := by
        simpa [Libp2p.VarintPut.machineBytes, last, writeBytes, write_byte] using returnTarget
      simpa [executeLoop, last] using
        finish_preserved s running last exitTarget valid
    · have more : 128 ≤ s.regs.rdx.toNat := by omega
      generalize hm : iteration s = mid
      have effect := iteration_effect s running more loopTarget exitTarget
      rw [hm] at effect
      obtain ⟨regs, pc, mem, status⟩ := effect
      have enough' : (mid.regs.rdx >>> (7 * fuel)).toNat < 128 := by
        rw [regs, ← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have loop' : canonical mid.rip = true := by rwa [pc]
      have exit' : canonical (mid.rip + 27#64) = true := by rwa [pc]
      have target' :
          let bytes := Libp2p.VarintPut.machineBytes (fuel + 1) mid.regs.rdx
          canonical (((writeBytes mid.mem mid.regs.rcx bytes).writeSize .q mid.regs.rsi
            (mid.regs.rcx + BitVec.ofNat 64 bytes.length - mid.regs.rsi - 8)).readSize .q mid.regs.rsp) = true := by
        simp only [regs, mem, write_byte]
        simpa [Libp2p.VarintPut.machineBytes, last, writeBytes, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_comm] using returnTarget
      have result := ih mid status enough' loop' exit' target'
      have saved : preservedRegs mid.regs = preservedRegs s.regs := by
        rw [regs]
        rfl
      simpa [executeLoop, last, hm] using result.trans saved

/-- Load the value, clear the fixed output bytes, and establish the cursor. -/
def enter (s : Cpu) : Cpu :=
  [⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0), 8⟩,
   ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩].foldl
     (fun state instruction => step instruction state) s

theorem enter_effect (s : Cpu) (running : s.ms = none) :
    let t := enter s
    t.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi, rcx := s.regs.rsi + 8} ∧
    t.mem = (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0 ∧
    t.rip = s.rip + 23#64 ∧ t.ms = none := by
  unfold enter
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
  have loaded := load_effect s running
  change a.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi} ∧
    a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at loaded
  let b := step ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩ a
  have cleared1 := clear_effect a loaded.2.2.2 8
  change b.mem = a.mem.writeSize .q (a.regs.rsi + 8) 0 ∧ b.rip = a.rip + 8#64 ∧
    b.regs = a.regs ∧ b.ms = none at cleared1
  let c := step ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0), 8⟩ b
  have cleared2 := clear_effect b cleared1.2.2.2 16
  change c.mem = b.mem.writeSize .q (b.regs.rsi + 16) 0 ∧ c.rip = b.rip + 8#64 ∧
    c.regs = b.regs ∧ c.ms = none at cleared2
  have cursor := cursor_effect c cleared2.2.2.2
  change (step ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩ c).regs = _ ∧ _
  rw [cursor.1, cleared2.2.2.1, cleared1.2.2.1, loaded.1,
      cursor.2.2.1, cleared2.1, cleared1.1, loaded.2.2.1,
      cursor.2.1, cleared2.2.1, cleared1.2.1, loaded.2.1, cursor.2.2.2]
  simp [BitVec.add_assoc, cleared1.2.2.1, loaded.1]

private theorem encoded_length_address (output length : BitVec 64) :
    output + 8 + length - output - 8#64 = length := by
  change output + 8#64 + length - output - 8#64 = length
  rw [BitVec.sub_sub, BitVec.add_comm (output + 8#64) length, BitVec.add_sub_cancel]

set_option maxHeartbeats 500000 in
/-- The decoded x86-64 invocation writes the EthLib reference encoding.
    Artifact fetch, ABI framing and full trace obligations remain separate. -/
theorem decoded_execution_reference (s : Cpu) (running : s.ms = none)
    (loopTarget : canonical (s.rip + 23#64) = true)
    (exitTarget : canonical (s.rip + 50#64) = true)
    (returnTarget :
      let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
      let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
      let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
      canonical (((writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
        (BitVec.ofNat 64 bytes.length)).readSize .q s.regs.rsp) = true) :
    let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
    let memory := (writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
      (BitVec.ofNat 64 bytes.length)
    let t := executeLoop 9 (enter s)
    t.mem = memory ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.rip = memory.readSize .q s.regs.rsp ∧ t.ms = none := by
  generalize he : enter s = entered
  have effect := enter_effect s running
  rw [he] at effect
  obtain ⟨regs, mem, pc, status⟩ := effect
  have enough : (entered.regs.rdx >>> (7 * 9)).toNat < 128 := by
    rw [regs]
    exact Libp2p.VarintPut.terminal_after_nine_shifts _
  have loop' : canonical entered.rip = true := by rwa [pc]
  have exit' : canonical (entered.rip + 27#64) = true := by
    simpa [pc, BitVec.add_assoc] using exitTarget
  have target' :
      let bytes := Libp2p.VarintPut.machineBytes 10 entered.regs.rdx
      canonical (((writeBytes entered.mem entered.regs.rcx bytes).writeSize .q entered.regs.rsi
        (entered.regs.rcx + BitVec.ofNat 64 bytes.length - entered.regs.rsi - 8)).readSize .q entered.regs.rsp) = true := by
    rw [regs, mem]
    dsimp only
    rw [Libp2p.VarintPut.machineBytes_eq_reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))]
    have address := encoded_length_address s.regs.rsi
      (BitVec.ofNat 64 ((Libp2p.VarintPut.reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))).map UInt8.toBitVec).length)
    change s.regs.rsi + 8 + _ - s.regs.rsi - 8 = _ at address
    rw [address]
    exact returnTarget
  have result := executeLoop_effect 9 entered status enough loop' exit' target'
  rw [regs, mem] at result
  dsimp only at result ⊢
  rw [Libp2p.VarintPut.machineBytes_eq_reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))] at result
  have address := encoded_length_address s.regs.rsi
    (BitVec.ofNat 64 ((Libp2p.VarintPut.reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))).map UInt8.toBitVec).length)
  change s.regs.rsi + 8 + _ - s.regs.rsi - 8 = _ at address
  rw [address] at result
  exact result

/-- The entire decoded invocation preserves the non-scratch general registers. -/
theorem invocation_preserved (s : Cpu) (running : s.ms = none)
    (loopTarget : canonical (s.rip + 23#64) = true)
    (exitTarget : canonical (s.rip + 50#64) = true)
    (returnTarget :
      let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
      let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
      let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
      canonical (((writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
        (BitVec.ofNat 64 bytes.length)).readSize .q s.regs.rsp) = true) :
    preservedRegs (executeLoop 9 (enter s)).regs = preservedRegs s.regs := by
  generalize he : enter s = entered
  have effect := enter_effect s running
  rw [he] at effect
  obtain ⟨regs, mem, pc, status⟩ := effect
  have enough : (entered.regs.rdx >>> (7 * 9)).toNat < 128 := by
    rw [regs]
    exact Libp2p.VarintPut.terminal_after_nine_shifts _
  have loop' : canonical entered.rip = true := by rwa [pc]
  have exit' : canonical (entered.rip + 27#64) = true := by
    simpa [pc, BitVec.add_assoc] using exitTarget
  have target' :
      let bytes := Libp2p.VarintPut.machineBytes 10 entered.regs.rdx
      canonical (((writeBytes entered.mem entered.regs.rcx bytes).writeSize .q entered.regs.rsi
        (entered.regs.rcx + BitVec.ofNat 64 bytes.length - entered.regs.rsi - 8)).readSize .q entered.regs.rsp) = true := by
    rw [regs, mem]
    dsimp only
    rw [Libp2p.VarintPut.machineBytes_eq_reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))]
    have address := encoded_length_address s.regs.rsi
      (BitVec.ofNat 64 ((Libp2p.VarintPut.reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))).map UInt8.toBitVec).length)
    change s.regs.rsi + 8 + _ - s.regs.rsi - 8 = _ at address
    rw [address]
    exact returnTarget
  have result := executeLoop_preserved 9 entered status enough loop' exit' target'
  have saved : preservedRegs entered.regs = preservedRegs s.regs := by
    rw [regs]
    rfl
  simpa [he] using result.trans saved

theorem writeN_frame (m : Mem) (p a v : Val) (n : Nat)
    (away : ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    (m.writeN p v n).read a = m.read a := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (j : Nat) (inside : j < n) : a ≠ p + 1#64 + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+j) (by omega)
    exact (ih _ _ _ tail).trans (Mem.read_write_ne _ _ _ _ head)

/-- A write disjoint from code preserves the image used by instruction fetch. -/
theorem preserve_image_writeN {base : Val} {m : Mem} (loaded : ImageLoaded base m)
    (p v : Val) (n : Nat)
    (apart : ∀ i < image.length, ∀ j < n,
      base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeN p v n) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  apply Eq.trans _ loaded
  apply List.map_congr_left
  intro i hi
  have inImage : i < image.length := by simpa using hi
  rw [writeN_frame m p (base + BitVec.ofNat 64 i) v n (apart i inImage)]

private theorem Within.mono {r w r' w' : Val → Prop} {o : Observation}
    (inside : Within r w o) (reads : ∀ a, r a → r' a) (writes : ∀ a, w a → w' a) :
    Within r' w' o :=
  ⟨fun p n h i hi => reads _ (inside.1 p n h i hi),
   fun p n h i hi => writes _ (inside.2 p n h i hi)⟩

private theorem Runs.mono {r w r' w' : Val → Prop} {base : Val} {events : List Observation} {s t : Cpu}
    (run : Runs base r w events s t) (reads : ∀ a, r a → r' a) (writes : ∀ a, w a → w' a) :
    Runs base r' w' events s t := by
  induction run with
  | refl => exact .refl _
  | step running fetched seen footprint _ ih => exact .step running fetched seen (footprint.mono reads writes) ih

private theorem region_shift (p : Val) {offset size extent : Nat} {a : Val}
    (fits : offset + size ≤ extent) (inside : Region (p + BitVec.ofNat 64 offset) size a) :
    Region p extent a := by
  obtain ⟨j, bound, rfl⟩ := inside
  exact ⟨offset + j, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem Within.read_only {r w : Val → Prop} {o : Observation} {p : Val} {n : Nat}
    (read : o.read = some (p, n)) (write : o.write = none)
    (allowed : ∀ a, Region p n a → r a) : Within r w o := by
  rw [Within, read, write]
  constructor
  · intro q k h j hj
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact allowed _ ⟨j, hj, rfl⟩
  · simp

private theorem Within.write_only {r w : Val → Prop} {o : Observation} {p : Val} {n : Nat}
    (read : o.read = none) (write : o.write = some (p, n))
    (allowed : ∀ a, Region p n a → w a) : Within r w o := by
  rw [Within, read, write]
  constructor
  · simp
  · intro q k h j hj
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact allowed _ ⟨j, hj, rfl⟩

private theorem Within.no_access {r w : Val → Prop} {o : Observation}
    (read : o.read = none) (write : o.write = none) : Within r w o := by
  simp [Within, read, write]

theorem Runs.append {base : Val} {s t u : Cpu} {a b : List Observation} {r w : Val → Prop}
    (first : Runs base r w a s t) (second : Runs base r w b t u) : Runs base r w (a ++ b) s u := by
  induction first with
  | refl => simpa using second
  | step running fetched seen footprint rest ih =>
    exact Runs.step running fetched seen footprint (ih second)

set_option maxHeartbeats 1000000 in
/-- Replay the four setup instructions assuming both cleared images stay loaded. -/
theorem enter_steps (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loaded1 : ImageLoaded base (s.mem.writeSize .q (s.regs.rsi + 8) 0))
    (loaded2 : ImageLoaded base ((s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0)) :
    Runs base (CallRead s) (Region s.regs.rsi 24) (setupTrace base s.regs.rdi s.regs.rsi) s (enter s) := by
  let a := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
  have loadedInput := load_effect s running
  change a.regs = {s.regs with rdx := s.mem.readSize .q s.regs.rdi} ∧
    a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at loadedInput
  let b := step ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩ a
  have first := clear_effect a loadedInput.2.2.2 8
  change b.mem = a.mem.writeSize .q (a.regs.rsi + 8) 0 ∧ b.rip = a.rip + 8#64 ∧
    b.regs = a.regs ∧ b.ms = none at first
  let c := step ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0), 8⟩ b
  have second := clear_effect b first.2.2.2 16
  change c.mem = b.mem.writeSize .q (b.regs.rsi + 16) 0 ∧ c.rip = b.rip + 8#64 ∧
    c.regs = b.regs ∧ c.ms = none at second
  have f0 : fetch base s = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ := by
    exact fetch_site base s 0 (by decide) loaded (by simpa [offsets] using entry)
  have address1 : a.rip = base + BitVec.ofNat 64 offsets[1] := by
    simpa only [offsets, List.getElem_cons_succ, List.getElem_cons_zero, entry] using loadedInput.2.1
  have live1 : ImageLoaded base a.mem := (congrArg (ImageLoaded base) loadedInput.2.2.1).mpr loaded
  have f1' := fetch_site base a 1 (by decide) live1 address1
  have f1 : fetch base a = some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩ := by
    exact f1'
  have address2 : b.rip = base + BitVec.ofNat 64 offsets[2] := by
    simp only [offsets, List.getElem_cons_succ, List.getElem_cons_zero,
      first.2.1, loadedInput.2.1, entry, BitVec.add_assoc]
    rfl
  have live2 : ImageLoaded base b.mem := by
    simpa only [first.1, loadedInput.1, loadedInput.2.2.1] using loaded1
  have f2' := fetch_site base b 2 (by decide) live2 address2
  have f2 : fetch base b = some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0), 8⟩ := by
    exact f2'
  have address3 : c.rip = base + BitVec.ofNat 64 offsets[3] := by
    simp only [offsets, List.getElem_cons_succ, List.getElem_cons_zero,
      second.2.1, first.2.1, loadedInput.2.1, entry, BitVec.add_assoc]
    rfl
  have live3 : ImageLoaded base c.mem := by
    simpa only [second.1, first.1, first.2.2.1, loadedInput.1, loadedInput.2.2.1] using loaded2
  have f3' := fetch_site base c 3 (by decide) live3 address3
  have f3 : fetch base c = some ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩ := by
    exact f3'
  change Runs base (CallRead s) (Region s.regs.rsi 24) (setupTrace base s.regs.rdi s.regs.rsi) s (step ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩ c)
  refine .step running f0 ?_ ?_ (.step loadedInput.2.2.2 f1 ?_ ?_ (.step first.2.2.2 f2 ?_ ?_
    (.step second.2.2.2 f3 ?_ (.no_access rfl rfl) (.refl _))))
  · simp [observe, Ea.addr, Ea.offset, Regs.get, entry]
  · exact .read_only (show (observe s _).read = some (s.regs.rdi, 8) by simp [observe, Ea.addr, Ea.offset, Regs.get]) rfl
      (fun _ inside => Or.inl inside)
  · change observe a ⟨.mov .q (.mem {base := some .rsi, disp := 8#64}) (.imm 0), 8⟩ = _
    simp [observe, Ea.addr, Ea.offset, Regs.get, address1, offsets, loadedInput.1]
  · apply Within.write_only rfl (p := s.regs.rsi + 8#64) (n := 8)
    · change (observe a ⟨.mov .q (.mem {base := some .rsi, disp := 8#64}) (.imm 0), 8⟩).write = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, loadedInput.1]
    · exact fun _ inside => region_shift s.regs.rsi (offset := 8) (by decide) inside
  · change observe b ⟨.mov .q (.mem {base := some .rsi, disp := 16#64}) (.imm 0), 8⟩ = _
    simp [observe, Ea.addr, Ea.offset, Regs.get, address2, offsets, first.2.2.1, loadedInput.1]
  · apply Within.write_only rfl (p := s.regs.rsi + 16#64) (n := 8)
    · change (observe b ⟨.mov .q (.mem {base := some .rsi, disp := 16#64}) (.imm 0), 8⟩).write = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, first.2.2.1, loadedInput.1]
    · exact fun _ inside => region_shift s.regs.rsi (offset := 16) (by decide) inside

  · change observe c ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩ = _
    simp [observe, address3, offsets]

/-- Output/code separation discharges both image-preservation premises. -/
theorem enter_steps_safe (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (apart : ∀ i < image.length, ∀ j < 24,
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    Runs base (CallRead s) (Region s.regs.rsi 24) (setupTrace base s.regs.rdi s.regs.rsi) s (enter s) := by
  have first : ImageLoaded base (s.mem.writeSize .q (s.regs.rsi + 8) 0) := by
    apply preserve_image_writeN loaded (s.regs.rsi + 8) 0 8
    intro i hi j hj
    have separate := apart i hi (8 + j) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using separate
  have second : ImageLoaded base ((s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0) := by
    apply preserve_image_writeN first (s.regs.rsi + 16) 0 8
    intro i hi j hj
    have separate := apart i hi (16 + j) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using separate
  exact enter_steps base s loaded running entry first second

/-- A continuing iteration preserves the loaded code image when its byte is separate. -/
theorem iteration_image (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (continued : 128 ≤ s.regs.rdx.toNat)
    (loopTarget : canonical s.rip = true) (exitTarget : canonical (s.rip + 27#64) = true)
    (apart : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ s.regs.rcx) :
    ImageLoaded base (iteration s).mem := by
  have effect := iteration_effect s running continued loopTarget exitTarget
  rw [effect.2.2.1]
  apply preserve_image_writeN loaded s.regs.rcx (Value.trunc .b (s.regs.rdx ||| 128#64)) 1
  intro i hi j hj
  have z : j = 0 := by omega
  subst j
  simpa using apart i hi

set_option maxHeartbeats 1000000 in
/-- The continuing loop is a sequence of eight fetched model steps. -/
theorem iteration_steps (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (atLoop : s.rip = base + 23#64)
    (continued : 128 ≤ s.regs.rdx.toNat)
    (loopTarget : canonical s.rip = true) (exitTarget : canonical (s.rip + 27#64) = true)
    (apart : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ s.regs.rcx) :
    Runs base (CallRead s) (Region s.regs.rcx 1) (continuedTrace base s.regs.rcx) s (iteration s) := by
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 20#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagFalse : a.flags.cf = false := by simp [compared.2.2.2.2, show ¬ s.regs.rdx.toNat < 128 by omega]
  simp only [flagFalse, Bool.false_eq_true, if_false] at branch
  let b := step ⟨.jcc .b 18, 2⟩ a
  change b.rip = a.rip + 2#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have prepared := prepare_continued_effect b branch.2.2.2
  let c := step ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩
    (step ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩ b)
  change c.regs = { b.regs with rax := Value.trunc .d (Value.trunc .d b.regs.rdx ||| 128#64) } ∧
    c.rip = b.rip + 7#64 ∧ c.mem = b.mem ∧ c.ms = none at prepared
  have stored := byte_store_effect c prepared.2.2.2 .rax
  let d := step ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩ c
  change d.mem = c.mem.writeSize .b c.regs.rcx (c.getReg .b .rax) ∧
    d.rip = c.rip + 2#64 ∧ d.regs = c.regs ∧ d.ms = none at stored
  have incremented := increment_effect d stored.2.2.2
  let e := step ⟨.un .inc .q (.reg .rcx), 3⟩ d
  change e.regs = { d.regs with rcx := d.regs.rcx + 1 } ∧ e.rip = d.rip + 3#64 ∧
    e.mem = d.mem ∧ e.ms = none at incremented
  have shifted := shift_effect e incremented.2.2.2
  let f := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ e
  change f.regs = { e.regs with rdx := e.regs.rdx >>> 7 } ∧ f.rip = e.rip + 4#64 ∧
    f.mem = e.mem ∧ f.ms = none at shifted
  have back : f.rip + 18446744073709551591#64 = s.rip := by
    rw [shifted.2.1, incremented.2.1, stored.2.1, prepared.2.1, branch.1, compared.2.1]
    simp [BitVec.add_assoc]
  have validBack : canonical (f.rip + 18446744073709551591#64) = true := by simpa [back] using loopTarget
  let k := step ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩ b
  have copy := copy_low_effect b branch.2.2.2
  change k.regs = {b.regs with rax := Value.trunc .d b.regs.rdx} ∧ k.rip = b.rip + 2#64 ∧
    k.mem = b.mem ∧ k.ms = none at copy
  have liveA : ImageLoaded base a.mem := (congrArg (ImageLoaded base) compared.2.2.1).mpr loaded
  have liveB : ImageLoaded base b.mem := (congrArg (ImageLoaded base) branch.2.2.1).mpr liveA
  have liveK : ImageLoaded base k.mem := (congrArg (ImageLoaded base) copy.2.2.1).mpr liveB
  have liveC : ImageLoaded base c.mem := (congrArg (ImageLoaded base) prepared.2.2.1).mpr liveB
  have cursor : c.regs.rcx = s.regs.rcx := by simp [prepared.1, branch.2.1, compared.1]
  have liveD : ImageLoaded base d.mem := by
    rw [stored.1, cursor]
    apply preserve_image_writeN liveC s.regs.rcx (c.getReg .b .rax) 1
    intro i hi j hj
    have z : j = 0 := by omega
    subst j
    simpa using apart i hi
  have liveE : ImageLoaded base e.mem := (congrArg (ImageLoaded base) incremented.2.2.1).mpr liveD
  have liveF : ImageLoaded base f.mem := (congrArg (ImageLoaded base) shifted.2.2.1).mpr liveE
  have pcA : a.rip = base + BitVec.ofNat 64 offsets[5] := by
    simp only [compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcB : b.rip = base + BitVec.ofNat 64 offsets[6] := by
    simp only [branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcK : k.rip = base + BitVec.ofNat 64 offsets[7] := by
    simp only [copy.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcC : c.rip = base + BitVec.ofNat 64 offsets[8] := by
    simp only [prepared.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + BitVec.ofNat 64 offsets[9] := by
    simp only [stored.2.1, prepared.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcE : e.rip = base + BitVec.ofNat 64 offsets[10] := by
    simp only [incremented.2.1, stored.2.1, prepared.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcF : f.rip = base + BitVec.ofNat 64 offsets[11] := by
    simp only [shifted.2.1, incremented.2.1, stored.2.1, prepared.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have fetch4 := fetch_site base s 4 (by decide) loaded (by simpa [offsets] using atLoop)
  have fetch5 := fetch_site base a 5 (by decide) liveA pcA
  have fetch6 := fetch_site base b 6 (by decide) liveB pcB
  have fetch7 := fetch_site base k 7 (by decide) liveK pcK
  have fetch8 := fetch_site base c 8 (by decide) liveC pcC
  have fetch9 := fetch_site base d 9 (by decide) liveD pcD
  have fetch10 := fetch_site base e 10 (by decide) liveE pcE
  have fetch11 := fetch_site base f 11 (by decide) liveF pcF
  change Runs base (CallRead s) (Region s.regs.rcx 1) (continuedTrace base s.regs.rcx) s (step ⟨.jmp (.rel (-27)), 2⟩ f)
  refine .step running fetch4 ?_ (.no_access rfl rfl) (.step compared.2.2.2.1 fetch5 ?_
    (.no_access rfl rfl) (.step branch.2.2.2 fetch6 ?_ (.no_access rfl rfl)
      (.step copy.2.2.2 fetch7 ?_ (.no_access rfl rfl) (.step prepared.2.2.2 fetch8 ?_ ?_
        (.step stored.2.2.2 fetch9 ?_ (.no_access rfl rfl) (.step incremented.2.2.2 fetch10 ?_
          (.no_access rfl rfl) (.step shifted.2.2.2 fetch11 ?_ (.no_access rfl rfl) (.refl _))))))))
  · change observe s instructions[4]! = _
    simp [instructions, observe, atLoop]
  · change observe a instructions[5]! = _
    simp [instructions, observe, pcA, offsets]
  · change observe b instructions[6]! = _
    simp [instructions, observe, pcB, offsets]
  · change observe k instructions[7]! = _
    simp [instructions, observe, pcK, offsets]
  · change observe c instructions[8]! = _
    simp [instructions, observe, pcC, offsets, Ea.addr, Ea.offset, Regs.get, cursor]
  · apply Within.write_only rfl (p := s.regs.rcx) (n := 1)
    · change (observe c ⟨.mov .b (.mem {base := some .rcx, disp := 0#64}) (.reg .rax), 2⟩).write = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, cursor]
    · exact fun _ h => h
  · change observe d instructions[9]! = _
    simp [instructions, observe, pcD, offsets]
  · change observe e instructions[10]! = _
    simp [instructions, observe, pcE, offsets]
  · change observe f instructions[11]! = _
    simp [instructions, observe, pcF, offsets]

set_option maxHeartbeats 1000000 in
/-- Nine fetched instructions implement the final iteration and return. -/
theorem finish_steps (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (atLoop : s.rip = base + 23#64)
    (doneValue : s.regs.rdx.toNat < 128)
    (exitTarget : canonical (s.rip + 27#64) = true)
    (byteApart : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ s.regs.rcx)
    (wordApart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    Runs base (CallRead s) (fun a => Region s.regs.rcx 1 a ∨ Region s.regs.rsi 8 a) (terminalTrace base s.regs.rcx s.regs.rsi s.regs.rsp) s (finish s) := by
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have validBranch : canonical (a.rip + 20#64) = true := by simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 validBranch
  have flagTrue : a.flags.cf = true := by simp [compared.2.2.2.2, doneValue]
  simp only [flagTrue, if_true] at branch
  let b := step ⟨.jcc .b 18, 2⟩ a
  change b.rip = a.rip + 20#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  let c := step ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩ b
  have storedByte := byte_store_effect b branch.2.2.2 .rdx
  change c.mem = b.mem.writeSize .b b.regs.rcx (b.getReg .b .rdx) ∧ c.rip = b.rip + 2#64 ∧
    c.regs = b.regs ∧ c.ms = none at storedByte
  let d := step ⟨.un .inc .q (.reg .rcx), 3⟩ c
  have inc := increment_effect c storedByte.2.2.2
  change d.regs = {c.regs with rcx := c.regs.rcx + 1} ∧ d.rip = c.rip + 3#64 ∧
    d.mem = c.mem ∧ d.ms = none at inc
  let e := step ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩ d
  have sub := subtract_effect d inc.2.2.2
  change e.regs = {d.regs with rcx := d.regs.rcx - d.regs.rsi} ∧ e.rip = d.rip + 3#64 ∧
    e.mem = d.mem ∧ e.ms = none at sub
  let f := step ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩ e
  have pref :=  subtract_prefix_effect e sub.2.2.2
  change f.regs = {e.regs with rcx := e.regs.rcx - 8#64} ∧ f.rip = e.rip + 4#64 ∧
    f.mem = e.mem ∧ f.ms = none at pref
  let g := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩ f
  have storedLength := store_effect f pref.2.2.2
  change g.mem = f.mem.writeSize .q f.regs.rsi f.regs.rcx ∧ g.rip = f.rip + 3#64 ∧
    g.regs = f.regs ∧ g.ms = none at storedLength
  let h := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ g
  have zero := zero_effect g storedLength.2.2.2
  change h.regs = {g.regs with rax := 0} ∧ h.rip = g.rip + 2#64 ∧ h.mem = g.mem ∧ h.ms = none at zero
  have liveA : ImageLoaded base a.mem := (congrArg (ImageLoaded base) compared.2.2.1).mpr loaded
  have liveB : ImageLoaded base b.mem := (congrArg (ImageLoaded base) branch.2.2.1).mpr liveA
  have cursor : b.regs.rcx = s.regs.rcx := by rw [branch.2.1, compared.1]
  have liveC : ImageLoaded base c.mem := by
    rw [storedByte.1, cursor]
    apply preserve_image_writeN liveB s.regs.rcx (b.getReg .b .rdx) 1
    intro i hi j hj
    have z : j = 0 := by omega
    subst j
    simpa using byteApart i hi
  have liveD : ImageLoaded base d.mem := (congrArg (ImageLoaded base) inc.2.2.1).mpr liveC
  have liveE : ImageLoaded base e.mem := (congrArg (ImageLoaded base) sub.2.2.1).mpr liveD
  have liveF : ImageLoaded base f.mem := (congrArg (ImageLoaded base) pref.2.2.1).mpr liveE
  have output : f.regs.rsi = s.regs.rsi := by simp [pref.1, sub.1, inc.1, storedByte.2.2.1, branch.2.1, compared.1]
  have liveG : ImageLoaded base g.mem := by
    rw [storedLength.1, output]
    exact preserve_image_writeN liveF s.regs.rsi f.regs.rcx 8 wordApart
  have liveH : ImageLoaded base h.mem := (congrArg (ImageLoaded base) zero.2.2.1).mpr liveG
  have pcA : a.rip = base + BitVec.ofNat 64 offsets[5] := by
    simp only [compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcB : b.rip = base + BitVec.ofNat 64 offsets[12] := by
    simp only [branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcC : c.rip = base + BitVec.ofNat 64 offsets[13] := by
    simp only [storedByte.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcD : d.rip = base + BitVec.ofNat 64 offsets[14] := by
    simp only [inc.2.1, storedByte.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcE : e.rip = base + BitVec.ofNat 64 offsets[15] := by
    simp only [sub.2.1, inc.2.1, storedByte.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcF : f.rip = base + BitVec.ofNat 64 offsets[16] := by
    simp only [pref.2.1, sub.2.1, inc.2.1, storedByte.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcG : g.rip = base + BitVec.ofNat 64 offsets[17] := by
    simp only [storedLength.2.1, pref.2.1, sub.2.1, inc.2.1, storedByte.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have pcH : h.rip = base + BitVec.ofNat 64 offsets[18] := by
    simp only [zero.2.1, storedLength.2.1, pref.2.1, sub.2.1, inc.2.1, storedByte.2.1, branch.1, compared.2.1, atLoop, offsets, List.getElem_cons_succ, List.getElem_cons_zero, BitVec.add_assoc]
    rfl
  have fetch4 := fetch_site base s 4 (by decide) loaded (by simpa [offsets] using atLoop)
  have fetch5 := fetch_site base a 5 (by decide) liveA pcA
  have fetch12 := fetch_site base b 12 (by decide) liveB pcB
  have fetch13 := fetch_site base c 13 (by decide) liveC pcC
  have fetch14 := fetch_site base d 14 (by decide) liveD pcD
  have fetch15 := fetch_site base e 15 (by decide) liveE pcE
  have fetch16 := fetch_site base f 16 (by decide) liveF pcF
  have fetch17 := fetch_site base g 17 (by decide) liveG pcG
  have fetch18 := fetch_site base h 18 (by decide) liveH pcH
  change Runs base (CallRead s) (fun a => Region s.regs.rcx 1 a ∨ Region s.regs.rsi 8 a) (terminalTrace base s.regs.rcx s.regs.rsi s.regs.rsp) s (step ⟨.ret, 1⟩ h)
  have rsp : h.regs.rsp = s.regs.rsp := by
    simp [zero.1, storedLength.2.2.1, pref.1, sub.1, inc.1, storedByte.2.2.1, branch.2.1, compared.1]
  refine .step running fetch4 ?_ (.no_access rfl rfl) (.step compared.2.2.2.1 fetch5 ?_
    (.no_access rfl rfl) (.step branch.2.2.2 fetch12 ?_ ?_
      (.step storedByte.2.2.2 fetch13 ?_ (.no_access rfl rfl) (.step inc.2.2.2 fetch14 ?_
        (.no_access rfl rfl) (.step sub.2.2.2 fetch15 ?_ (.no_access rfl rfl)
          (.step pref.2.2.2 fetch16 ?_ ?_ (.step storedLength.2.2.2 fetch17 ?_
            (.no_access rfl rfl) (.step zero.2.2.2 fetch18 ?_ ?_ (.refl _)))))))))
  · change observe s instructions[4]! = _
    simp [instructions, observe, atLoop]
  · change observe a instructions[5]! = _
    simp [instructions, observe, pcA, offsets]
  · change observe b instructions[12]! = _
    simp [instructions, observe, pcB, offsets, Ea.addr, Ea.offset, Regs.get, cursor]
  · apply Within.write_only rfl (p := s.regs.rcx) (n := 1)
    · change (observe b ⟨.mov .b (.mem {base := some .rcx, disp := 0#64}) (.reg .rdx), 2⟩).write = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, cursor]
    · exact fun _ inside => Or.inl inside
  · change observe c instructions[13]! = _
    simp [instructions, observe, pcC, offsets]
  · change observe d instructions[14]! = _
    simp [instructions, observe, pcD, offsets]
  · change observe e instructions[15]! = _
    simp [instructions, observe, pcE, offsets]
  · change observe f instructions[16]! = _
    simp [instructions, observe, pcF, offsets, Ea.addr, Ea.offset, Regs.get, output]
  · apply Within.write_only rfl (p := s.regs.rsi) (n := 8)
    · change (observe f ⟨.mov .q (.mem {base := some .rsi, disp := 0#64}) (.reg .rcx), 3⟩).write = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, output]
    · exact fun _ inside => Or.inr inside
  · change observe g instructions[17]! = _
    simp [instructions, observe, pcG, offsets]
  · change observe h instructions[18]! = _
    simp [instructions, observe, pcH, offsets, rsp]
  · exact Within.read_only (p := s.regs.rsp) (n := 8) (by
      change some (h.regs.rsp, 8) = _
      rw [rsp]) rfl (fun _ inside => Or.inr inside)

/-- Every bounded iteration is fetched from the preserved image and retired. -/
theorem executeLoop_steps (base : Val) (fuel : Nat) (s : Cpu)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (atLoop : s.rip = base + 23#64)
    (enough : (s.regs.rdx >>> (7 * fuel)).toNat < 128)
    (loopTarget : canonical s.rip = true) (exitTarget : canonical (s.rip + 27#64) = true)
    (byteApart : ∀ i < image.length, ∀ j, j ≤ fuel →
      base + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (wordApart : ∀ i < image.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    let trace := loopTrace base s.regs.rsi s.regs.rsp fuel s.regs.rcx s.regs.rdx
    trace.length ≤ 8 * fuel + 9 ∧ Runs base (CallRead s) (fun a => Region s.regs.rcx (fuel + 1) a ∨ Region s.regs.rsi 8 a) trace s (executeLoop fuel s) := by
  induction fuel generalizing s with
  | zero =>
    have last : s.regs.rdx.toNat < 128 := by simpa using enough
    have byte : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ s.regs.rcx := by
      intro i hi
      simpa using byteApart i hi 0 (by omega)
    exact ⟨by simp [loopTrace, terminalTrace], by simpa [executeLoop, loopTrace] using finish_steps base s loaded running atLoop last exitTarget byte wordApart⟩
  | succ fuel ih =>
    by_cases last : s.regs.rdx.toNat < 128
    · have byte : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ s.regs.rcx := by
        intro i hi
        simpa using byteApart i hi 0 (by omega)
      exact ⟨by simp [loopTrace, terminalTrace, last], by
        simp only [executeLoop, loopTrace, last, if_true]
        apply (finish_steps base s loaded running atLoop last exitTarget byte wordApart).mono (fun _ h => h)
        rintro _ (⟨j, hj, rfl⟩ | inside)
        · exact Or.inl ⟨j, by omega, rfl⟩
        · exact Or.inr inside⟩
    · have more : 128 ≤ s.regs.rdx.toNat := by omega
      have byte : ∀ i < image.length, base + BitVec.ofNat 64 i ≠ s.regs.rcx := by
        intro i hi
        simpa using byteApart i hi 0 (by omega)
      generalize hm : iteration s = mid
      have first := iteration_steps base s loaded running atLoop more loopTarget exitTarget byte
      rw [hm] at first
      have effect := iteration_effect s running more loopTarget exitTarget
      rw [hm] at effect
      obtain ⟨regs, pc, mem, status⟩ := effect
      have loaded' : ImageLoaded base mid.mem := by
        rw [← hm]
        exact iteration_image base s loaded running more loopTarget exitTarget byte
      have atLoop' : mid.rip = base + 23#64 := by rwa [pc]
      have enough' : (mid.regs.rdx >>> (7 * fuel)).toNat < 128 := by
        rw [regs, ← BitVec.shiftRight_add]
        simpa [Nat.mul_succ, Nat.add_comm] using enough
      have loop' : canonical mid.rip = true := by rwa [pc]
      have exit' : canonical (mid.rip + 27#64) = true := by rwa [pc]
      have bytes' : ∀ i < image.length, ∀ j, j ≤ fuel →
          base + BitVec.ofNat 64 i ≠ mid.regs.rcx + BitVec.ofNat 64 j := by
        intro i hi j hj
        rw [regs]
        have separate := byteApart i hi (j + 1) (by omega)
        have address : s.regs.rcx + 1#64 + BitVec.ofNat 64 j = s.regs.rcx + BitVec.ofNat 64 (j + 1) := by
          simp only [BitVec.ofNat_add]
          rw [BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc]
        change base + BitVec.ofNat 64 i ≠ s.regs.rcx + 1#64 + BitVec.ofNat 64 j
        rw [address]
        exact separate
      have word' : ∀ i < image.length, ∀ j < 8,
          base + BitVec.ofNat 64 i ≠ mid.regs.rsi + BitVec.ofNat 64 j := by
        intro i hi j hj
        rw [regs]
        exact wordApart i hi j hj
      obtain ⟨bound, rest⟩ := ih mid loaded' status atLoop' enough' loop' exit' bytes' word'
      have path : loopTrace base s.regs.rsi s.regs.rsp (fuel + 1) s.regs.rcx s.regs.rdx =
          continuedTrace base s.regs.rcx ++ loopTrace base mid.regs.rsi mid.regs.rsp fuel mid.regs.rcx mid.regs.rdx := by
        simp [loopTrace, last, regs]
      refine ⟨by rw [path]; simp [continuedTrace]; omega, ?_⟩
      rw [path]
      simp only [executeLoop, last, if_false]
      rw [hm]
      apply Runs.append (first.mono (fun _ h => h) ?_) (rest.mono ?_ ?_)
      · rintro _ ⟨j, hj, rfl⟩
        exact Or.inl ⟨j, by omega, rfl⟩
      · intro a inside
        simpa only [CallRead, regs] using inside
      · intro a inside
        rw [regs] at inside
        rcases inside with bytes | length
        · exact Or.inl (region_shift s.regs.rcx (offset := 1) (by omega) bytes)
        · exact Or.inr length

/-- The decoded invocation follows at most 85 fetched x86-64 steps. -/
theorem decoded_execution_steps (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (base + 23#64) = true)
    (exitTarget : canonical (base + 50#64) = true)
    (apart : ∀ i < image.length, ∀ j < 24,
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    (callTrace base s).length ≤ 85 ∧ Runs base (CallRead s) (Region s.regs.rsi 24) (callTrace base s) s (executeLoop 9 (enter s)) := by
  generalize he : enter s = entered
  have effect := enter_effect s running
  rw [he] at effect
  obtain ⟨regs, mem, pc, status⟩ := effect
  have first := enter_steps_safe base s loaded running entry apart
  rw [he] at first
  have loaded1 : ImageLoaded base (s.mem.writeSize .q (s.regs.rsi + 8) 0) := by
    apply preserve_image_writeN loaded (s.regs.rsi + 8) 0 8
    intro i hi j hj
    have separate := apart i hi (8 + j) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using separate
  have loaded2 : ImageLoaded base ((s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0) := by
    apply preserve_image_writeN loaded1 (s.regs.rsi + 16) 0 8
    intro i hi j hj
    have separate := apart i hi (16 + j) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using separate
  have loaded' : ImageLoaded base entered.mem := (congrArg (ImageLoaded base) mem).mpr loaded2
  have atLoop : entered.rip = base + 23#64 := by rw [pc, entry]
  have enough : (entered.regs.rdx >>> (7 * 9)).toNat < 128 := by
    rw [regs]
    exact Libp2p.VarintPut.terminal_after_nine_shifts _
  have loop' : canonical entered.rip = true := by rwa [atLoop]
  have exit' : canonical (entered.rip + 27#64) = true := by simpa [atLoop, BitVec.add_assoc] using exitTarget
  have bytes' : ∀ i < image.length, ∀ j, j ≤ 9 →
      base + BitVec.ofNat 64 i ≠ entered.regs.rcx + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [regs]
    have separate := apart i hi (8 + j) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using separate
  have word' : ∀ i < image.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ entered.regs.rsi + BitVec.ofNat 64 j := by
    intro i hi j hj
    rw [regs]
    exact apart i hi j (by omega)
  obtain ⟨bound, rest⟩ := executeLoop_steps base 9 entered loaded' status atLoop enough loop' exit' bytes' word'
  have path : callTrace base s = setupTrace base s.regs.rdi s.regs.rsi ++
      loopTrace base entered.regs.rsi entered.regs.rsp 9 entered.regs.rcx entered.regs.rdx := by
    simp [callTrace, regs]
  rw [path]
  refine ⟨by simp [setupTrace]; omega, Runs.append first (rest.mono ?_ ?_)⟩
  · intro a inside
    simpa only [CallRead, regs] using inside
  · intro a inside
    rw [regs] at inside
    rcases inside with bytes | length
    · exact region_shift s.regs.rsi (offset := 8) (by decide) bytes
    · obtain ⟨j, hj, rfl⟩ := length
      exact ⟨j, by omega, rfl⟩

/-- Actual fetched x86-64 execution reaches the complete EthLib result. -/
theorem actual_execution_reference (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (base + 23#64) = true)
    (exitTarget : canonical (base + 50#64) = true)
    (apart : ∀ i < image.length, ∀ j < 24,
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (returnTarget :
      let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
      let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
      let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
      canonical (((writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
        (BitVec.ofNat 64 bytes.length)).readSize .q s.regs.rsp) = true) :
    let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
    let memory := (writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
      (BitVec.ofNat 64 bytes.length)
    let t := executeLoop 9 (enter s)
    (callTrace base s).length ≤ 85 ∧ Runs base (CallRead s) (Region s.regs.rsi 24) (callTrace base s) s t ∧ t.mem = memory ∧ t.regs.rax = 0 ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.rip = memory.readSize .q s.regs.rsp ∧ t.ms = none := by
  obtain ⟨bound, run⟩ := decoded_execution_steps base s loaded running entry loopTarget exitTarget apart
  have loop' : canonical (s.rip + 23#64) = true := by rwa [entry]
  have exit' : canonical (s.rip + 50#64) = true := by rwa [entry]
  exact ⟨bound, run, decoded_execution_reference s running loop' exit' returnTarget⟩

/-- A fetched run ending outside the code image has a first-return trace. -/
theorem Runs.toReplay {base stop : Val} {events : List Observation} {s t : Cpu} {r w : Val → Prop}
    (run : Runs base r w events s t) (outside : (stop - base).toNat ∉ offsets) (returned : t.rip = stop) :
    Replay base stop s events t ∧ ∀ e ∈ events, Within r w e := by
  induction run with
  | refl state => exact ⟨.done state returned, by simp⟩
  | @step state final instr event events running fetched seen footprint rest ih =>
    have before : state.rip ≠ stop := by
      intro hit
      have impossible : fetch base state = none := by
        unfold fetch
        rw [hit, if_neg outside]
      rw [impossible] at fetched
      contradiction
    subst event
    obtain ⟨replay, allowed⟩ := ih returned
    refine ⟨.next running before fetched replay, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | member
    · exact footprint
    · exact allowed e member

private theorem readWord_writeN (m : Mem) (read p v : Val) (n : Nat)
    (apart : ∀ i < 8, ∀ j < n, read + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.writeN p v n).readSize .q read = m.readSize .q read :=
  Mem.readN_congr _ _ _ 8 (fun i hi => writeN_frame m p _ v n (apart i hi))

private theorem readWord_writeSize (m : Mem) (read p v : Val)
    (apart : ∀ i < 8, ∀ j < 8, read + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.writeSize .q p v).readSize .q read = m.readSize .q read :=
  readWord_writeN m read p v 8 apart

private theorem readWord_writeBytes (m : Mem) (read p : Val) (bytes : List (BitVec 8))
    (apart : ∀ i < 8, ∀ j < bytes.length, read + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (writeBytes m p bytes).readSize .q read = m.readSize .q read := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons byte tail ih =>
    have later : ∀ i < 8, ∀ j < tail.length,
        read + BitVec.ofNat 64 i ≠ p + 1#64 + BitVec.ofNat 64 j := by
      intro i hi j hj
      have distinct := apart i hi (j + 1) (by simp; omega)
      have address : p + 1#64 + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (j + 1) := by
        simp only [BitVec.ofNat_add]
        rw [BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc]
      rw [address]
      exact distinct
    change (writeBytes (m.write p byte) (p + 1#64) tail).readSize .q read = _
    rw [ih _ _ later]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    apply Mem.read_write_ne
    have distinct := apart i hi 0 (by simp)
    simpa using distinct

/-- An output region disjoint from the return slot leaves the caller PC intact. -/
theorem return_address_preserved (s : Cpu)
    (apart : ∀ i < 8, ∀ j < 24, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
    ((writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
      (BitVec.ofNat 64 bytes.length)).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  dsimp only
  rw [readWord_writeSize]
  · rw [readWord_writeBytes]
    · rw [readWord_writeSize]
      · rw [readWord_writeSize]
        intro i hi j hj
        have h := apart i hi (8 + j) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
      · intro i hi j hj
        have h := apart i hi (16 + j) (by omega)
        simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
    · intro i hi j hj
      have bounded := Libp2p.VarintPut.reference_length_le (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
      have h := apart i hi (8 + j) (by simp only [List.length_map] at hj; omega)
      simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
  · intro i hi j hj
    exact apart i hi j (by omega)

/-- Fetched execution has a first-return trace and preserves the caller PC. -/
theorem actual_trace_reference (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (base + 23#64) = true)
    (exitTarget : canonical (base + 50#64) = true)
    (codeApart : ∀ i < image.length, ∀ j < 24,
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (stackApart : ∀ i < 8, ∀ j < 24,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (returnOutside : ((s.mem.readSize .q s.regs.rsp) - base).toNat ∉ offsets) :
    let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
    let memory := (writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
      (BitVec.ofNat 64 bytes.length)
    let t := executeLoop 9 (enter s)
    let trace := callTrace base s
    trace.length ≤ 85 ∧ Replay base (s.mem.readSize .q s.regs.rsp) s trace t ∧
      (∀ e ∈ trace, Within (CallRead s) (Region s.regs.rsi 24) e) ∧
      t.mem = memory ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none := by
  have preserved := return_address_preserved s stackApart
  have target :
      let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
      let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
      let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
      canonical (((writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
        (BitVec.ofNat 64 bytes.length)).readSize .q s.regs.rsp) = true := by
    dsimp only
    rw [preserved]
    exact returnCanonical
  obtain ⟨bound, run, mem, status, stack, pc, running'⟩ :=
    actual_execution_reference base s loaded running entry loopTarget exitTarget codeApart target
  have returned : (executeLoop 9 (enter s)).rip = s.mem.readSize .q s.regs.rsp := by
    rw [pc, preserved]
  obtain ⟨replay, footprint⟩ := run.toReplay returnOutside returned
  exact ⟨bound, replay, footprint, mem, status, stack, returned, running'⟩

/-- Writes through the byte cursor preserve every address outside its extent. -/
theorem writeBytes_frame (m : Mem) (p a : Val) (bytes : List (BitVec 8))
    (apart : ∀ j < bytes.length, a ≠ p + BitVec.ofNat 64 j) :
    (writeBytes m p bytes).read a = m.read a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b bs ih =>
    have head : a ≠ p := by simpa using apart 0 (by simp)
    have tail (j : Nat) (inside : j < bs.length) : a ≠ p + 1#64 + BitVec.ofNat 64 j := by
      have h := apart (j + 1) (by simp; omega)
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      simpa [Nat.add_comm] using h
    exact (ih _ _ tail).trans (Mem.read_write_ne _ _ _ _ head)

/-- The complete returned memory differs only within the 24-byte output. -/
theorem output_memory_frame (s : Cpu) (a : Val)
    (apart : ∀ j < 24, a ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
    ((writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
      (BitVec.ofNat 64 bytes.length)).read a = s.mem.read a := by
  dsimp only
  have word (m : Mem) (off : Nat) (v : Val) (within : off + 8 ≤ 24) :
      (m.writeSize .q (s.regs.rsi + BitVec.ofNat 64 off) v).read a = m.read a := by
    apply writeN_frame
    intro j hj
    change j < 8 at hj
    have h := apart (off + j) (by omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using h
  have first := word (writeBytes ((s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0) (s.regs.rsi + 8) ((Libp2p.VarintPut.reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))).map UInt8.toBitVec)) 0 (BitVec.ofNat 64 ((Libp2p.VarintPut.reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))).map UInt8.toBitVec).length) (by omega)
  simp only [BitVec.add_zero] at first
  rw [first]
  rw [writeBytes_frame]
  · have second := word (s.mem.writeSize .q (s.regs.rsi + 8) 0) 16 0 (by omega)
    have third := word s.mem 8 0 (by omega)
    exact second.trans third
  · intro j hj
    have bound := Libp2p.VarintPut.reference_length_le (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
    have h := apart (8 + j) (by simp only [List.length_map] at hj; omega)
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using h

/-- Fetched first-return refinement, including the register and memory frame. -/
theorem actual_trace_reference_frame (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (base + 23#64) = true)
    (exitTarget : canonical (base + 50#64) = true)
    (codeApart : ∀ i < image.length, ∀ j < 24,
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (stackApart : ∀ i < 8, ∀ j < 24,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (returnOutside : ((s.mem.readSize .q s.regs.rsp) - base).toNat ∉ offsets) :
    let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
    let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
    let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
    let memory := (writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
      (BitVec.ofNat 64 bytes.length)
    let t := executeLoop 9 (enter s)
    let trace := callTrace base s
    trace.length ≤ 85 ∧ Replay base (s.mem.readSize .q s.regs.rsp) s trace t ∧
      (∀ e ∈ trace, Within (CallRead s) (Region s.regs.rsi 24) e) ∧
      t.mem = memory ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      preservedRegs t.regs = preservedRegs s.regs ∧
      (∀ a, (∀ j < 24, a ≠ s.regs.rsi + BitVec.ofNat 64 j) → t.mem.read a = s.mem.read a) := by
  obtain ⟨bound, replay, footprint, mem, status, stack, pc, running'⟩ :=
    actual_trace_reference base s loaded running entry loopTarget exitTarget codeApart stackApart
      returnCanonical returnOutside
  have preserved := return_address_preserved s stackApart
  have target :
      let value := UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)
      let bytes := (Libp2p.VarintPut.reference value).map UInt8.toBitVec
      let cleared := (s.mem.writeSize .q (s.regs.rsi + 8) 0).writeSize .q (s.regs.rsi + 16) 0
      canonical (((writeBytes cleared (s.regs.rsi + 8) bytes).writeSize .q s.regs.rsi
        (BitVec.ofNat 64 bytes.length)).readSize .q s.regs.rsp) = true := by
    dsimp only
    rw [preserved]
    exact returnCanonical
  have loop' : canonical (s.rip + 23#64) = true := by simpa [entry] using loopTarget
  have exit' : canonical (s.rip + 50#64) = true := by simpa [entry] using exitTarget
  have regs := invocation_preserved s running loop' exit' target
  refine ⟨bound, replay, footprint, mem, status, stack, pc, running', regs, ?_⟩
  intro a apart
  rw [mem]
  exact output_memory_frame s a apart

end Libp2p.VarintPut.X86_64
