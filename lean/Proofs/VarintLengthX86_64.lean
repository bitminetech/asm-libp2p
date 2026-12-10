import Models.VarintLengthX86_64
import Proofs.VarintLength
import Std.Tactic.BVDecide

namespace Libp2p.VarintLength.X86_64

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

theorem initialize_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s
    after.regs = { s.regs with rax := 1 } ∧
    after.rip = s.rip + 5#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView, Value.trunc, Size.mask]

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
    (target : canonical (s.rip + 11#64) = true) :
    let after := step ⟨.jcc .b 9, 2⟩ s
    after.rip = (if s.flags.cf then s.rip + 11#64 else s.rip + 2#64) ∧
    after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
  cases h : s.flags.cf <;>
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRip, Cpu.setRipChecked,
      Cc.eval, BitVec.add_assoc, h, target]

set_option linter.unusedSimpArgs false in
theorem jump_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 18446744073709551600#64) = true) :
    let after := step ⟨.jmp (.rel (-18)), 2⟩ s
    after.rip = s.rip + 18446744073709551600#64 ∧ after.regs = s.regs ∧ after.mem = s.mem ∧ after.ms = none := by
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
    let after := step ⟨.un .inc .q (.reg .rax), 3⟩ s
    after.regs = { s.regs with rax := s.regs.rax + 1 } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Flags.addResult, Value.writeView,
    Value.trunc, Size.mask, and_full]

theorem store_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ s
    after.mem = s.mem.writeSize .q s.regs.rsi s.regs.rax ∧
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

/-- The input load and count initialization are fetched from the image. -/
theorem enter_steps (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base) :
    Runs base 2 s (step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
      (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s)) := by
  let a := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
  have effect := load_effect s running
  change a.regs = _ ∧ a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at effect
  have live : ImageLoaded base a.mem := (congrArg (ImageLoaded base) effect.2.2.1).mpr loaded
  have atA : a.rip = base + BitVec.ofNat 64 offsets[1] := by simp [effect.2.1, entry, offsets]
  have one := fetch_site base s 0 (by decide) loaded (by simp [offsets, entry])
  have two := fetch_site base a 1 (by decide) live atA
  exact .step running one (.step effect.2.2.2 two (.refl _))

/-- Exact input-read and instruction-fetch observations at entry. -/
theorem enter_trace (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base) :
    Retires base s [⟨base, 3, some (s.regs.rdi, 8), none⟩, ⟨base + 3, 5, none, none⟩]
      (step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
        (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s)) := by
  let a := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
  have effect := load_effect s running
  change a.regs = _ ∧ a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at effect
  have live : ImageLoaded base a.mem := (congrArg (ImageLoaded base) effect.2.2.1).mpr loaded
  have atA : a.rip = base + BitVec.ofNat 64 offsets[1] := by simp [effect.2.1, entry, offsets]
  have one := fetch_site base s 0 (by decide) loaded (by simp [offsets, entry])
  have two := fetch_site base a 1 (by decide) live atA
  have result := Retires.next running one (Retires.next effect.2.2.2 two (Retires.done _))
  change Retires base s [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩,
    observe a ⟨.mov .d (.reg .rax) (.imm 1), 5⟩] _ at result
  have firstObs : observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ =
      ⟨base, 3, some (s.regs.rdi, 8), none⟩ := by simp [observe, Ea.addr, Ea.offset, Regs.get, entry]
  have secondObs : observe a ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ = ⟨base + 3, 5, none, none⟩ := by
    simp [observe, effect.2.1, entry]
  simpa only [firstObs, secondObs] using result

/-- The continued loop executes compare, conditional branch, shift, increment and jump. -/
def iteration (s : Cpu) : Cpu :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩, ⟨.jcc .b 9, 2⟩,
   ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩, ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.jmp (.rel (-18)), 2⟩].foldl (fun state instruction => step instruction state) s

/-- A continuing loop iteration consists of five fetched instructions. -/
theorem iteration_steps (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (atLoop : s.rip = base + 8#64)
    (continued : 128 ≤ s.regs.rdx.toNat)
    (exitTarget : canonical (s.rip + 18#64) = true) :
    Runs base 5 s (iteration s) := by
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 11#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagFalse : a.flags.cf = false := by simp [compared.2.2.2.2, show ¬ s.regs.rdx.toNat < 128 by omega]
  simp only [flagFalse, Bool.false_eq_true, if_false] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 2#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have shifted := shift_effect b branch.2.2.2
  let c := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ b
  change c.regs = { b.regs with rdx := b.regs.rdx >>> 7 } ∧ c.rip = b.rip + 4#64 ∧ c.mem = b.mem ∧ c.ms = none at shifted
  have incremented := increment_effect c shifted.2.2.2
  let d := step ⟨.un .inc .q (.reg .rax), 3⟩ c
  change d.regs = { c.regs with rax := c.regs.rax + 1 } ∧ d.rip = c.rip + 3#64 ∧ d.mem = c.mem ∧ d.ms = none at incremented
  have liveA : ImageLoaded base a.mem := (congrArg (ImageLoaded base) compared.2.2.1).mpr loaded
  have liveB : ImageLoaded base b.mem := (congrArg (ImageLoaded base) branch.2.2.1).mpr liveA
  have liveC : ImageLoaded base c.mem := (congrArg (ImageLoaded base) shifted.2.2.1).mpr liveB
  have liveD : ImageLoaded base d.mem := (congrArg (ImageLoaded base) incremented.2.2.1).mpr liveC
  have pcA : a.rip = base + BitVec.ofNat 64 offsets[3] := by simp [compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcB : b.rip = base + BitVec.ofNat 64 offsets[4] := by simp [branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcC : c.rip = base + BitVec.ofNat 64 offsets[5] := by simp [shifted.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcD : d.rip = base + BitVec.ofNat 64 offsets[6] := by simp [incremented.2.1, shifted.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have f2 := fetch_site base s 2 (by decide) loaded (by simpa [offsets] using atLoop)
  have f3 := fetch_site base a 3 (by decide) liveA pcA
  have f4 := fetch_site base b 4 (by decide) liveB pcB
  have f5 := fetch_site base c 5 (by decide) liveC pcC
  have f6 := fetch_site base d 6 (by decide) liveD pcD
  change Runs base 5 s (step ⟨.jmp (.rel (-18)), 2⟩ d)
  exact .step running f2 (.step compared.2.2.2.1 f3 (.step branch.2.2.2 f4
    (.step shifted.2.2.2 f5 (.step incremented.2.2.2 f6 (.refl _)))))

/-- Instruction and data-address observations for one continuing iteration. -/
def iterationTrace (base : Val) : List Observation :=
  [⟨base + 8, 7, none, none⟩, ⟨base + 15, 2, none, none⟩,
   ⟨base + 17, 4, none, none⟩, ⟨base + 21, 3, none, none⟩,
   ⟨base + 24, 2, none, none⟩]

theorem iteration_trace (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (atLoop : s.rip = base + 8#64)
    (continued : 128 ≤ s.regs.rdx.toNat)
    (exitTarget : canonical (s.rip + 18#64) = true) :
    Retires base s (iterationTrace base) (iteration s) := by
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 11#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagFalse : a.flags.cf = false := by simp [compared.2.2.2.2, show ¬ s.regs.rdx.toNat < 128 by omega]
  simp only [flagFalse, Bool.false_eq_true, if_false] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 2#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have shifted := shift_effect b branch.2.2.2
  let c := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ b
  change c.regs = { b.regs with rdx := b.regs.rdx >>> 7 } ∧ c.rip = b.rip + 4#64 ∧ c.mem = b.mem ∧ c.ms = none at shifted
  have incremented := increment_effect c shifted.2.2.2
  let d := step ⟨.un .inc .q (.reg .rax), 3⟩ c
  change d.regs = { c.regs with rax := c.regs.rax + 1 } ∧ d.rip = c.rip + 3#64 ∧ d.mem = c.mem ∧ d.ms = none at incremented
  have liveA : ImageLoaded base a.mem := (congrArg (ImageLoaded base) compared.2.2.1).mpr loaded
  have liveB : ImageLoaded base b.mem := (congrArg (ImageLoaded base) branch.2.2.1).mpr liveA
  have liveC : ImageLoaded base c.mem := (congrArg (ImageLoaded base) shifted.2.2.1).mpr liveB
  have liveD : ImageLoaded base d.mem := (congrArg (ImageLoaded base) incremented.2.2.1).mpr liveC
  have pcA : a.rip = base + BitVec.ofNat 64 offsets[3] := by simp [compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcB : b.rip = base + BitVec.ofNat 64 offsets[4] := by simp [branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcC : c.rip = base + BitVec.ofNat 64 offsets[5] := by simp [shifted.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcD : d.rip = base + BitVec.ofNat 64 offsets[6] := by simp [incremented.2.1, shifted.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have f2 := fetch_site base s 2 (by decide) loaded (by simpa [offsets] using atLoop)
  have f3 := fetch_site base a 3 (by decide) liveA pcA
  have f4 := fetch_site base b 4 (by decide) liveB pcB
  have f5 := fetch_site base c 5 (by decide) liveC pcC
  have f6 := fetch_site base d 6 (by decide) liveD pcD
  change Retires base s _ (step ⟨.jmp (.rel (-18)), 2⟩ d)
  have result := Retires.next running f2 (Retires.next compared.2.2.2.1 f3 (Retires.next branch.2.2.2 f4
    (Retires.next shifted.2.2.2 f5 (Retires.next incremented.2.2.2 f6 (Retires.done _)))))
  change Retires base s [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩,
    observe a ⟨.jcc .b 9, 2⟩, observe b ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩,
    observe c ⟨.un .inc .q (.reg .rax), 3⟩, observe d ⟨.jmp (.rel (-18)), 2⟩] _ at result
  have oa : observe a ⟨.jcc .b 9, 2⟩ = ⟨base + 15, 2, none, none⟩ := by simp [observe, pcA, offsets]
  have ob : observe b ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ = ⟨base + 17, 4, none, none⟩ := by simp [observe, pcB, offsets]
  have oc : observe c ⟨.un .inc .q (.reg .rax), 3⟩ = ⟨base + 21, 3, none, none⟩ := by simp [observe, pcC, offsets]
  have od : observe d ⟨.jmp (.rel (-18)), 2⟩ = ⟨base + 24, 2, none, none⟩ := by simp [observe, pcD, offsets]
  rw [oa, ob, oc, od] at result
  simpa only [iterationTrace, observe, atLoop] using result

theorem iteration_effect (s : Cpu) (running : s.ms = none)
    (continued : 128 ≤ s.regs.rdx.toNat)
    (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 18#64) = true) :
    let t := iteration s
    t.regs = { s.regs with rdx := s.regs.rdx >>> 7, rax := s.regs.rax + 1 } ∧
    t.rip = s.rip ∧ t.mem = s.mem ∧ t.ms = none := by
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
      a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 11#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagFalse : a.flags.cf = false := by simp [compared.2.2.2.2, show ¬ s.regs.rdx.toNat < 128 by omega]
  simp only [flagFalse, Bool.false_eq_true, if_false] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 2#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have shifted := shift_effect b branch.2.2.2
  let c := step ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩ b
  change c.regs = { b.regs with rdx := b.regs.rdx >>> 7 } ∧ c.rip = b.rip + 4#64 ∧
      c.mem = b.mem ∧ c.ms = none at shifted
  have incremented := increment_effect c shifted.2.2.2
  let d := step ⟨.un .inc .q (.reg .rax), 3⟩ c
  change d.regs = { c.regs with rax := c.regs.rax + 1 } ∧ d.rip = c.rip + 3#64 ∧
      d.mem = c.mem ∧ d.ms = none at incremented
  have back : d.rip + 18446744073709551600#64 = s.rip := by
    rw [incremented.2.1, shifted.2.1, branch.1, compared.2.1]
    bv_decide
  have validBack : canonical (d.rip + 18446744073709551600#64) = true := by simpa [back] using loopTarget
  have jumped := jump_effect d incremented.2.2.2 validBack
  change (step ⟨.jmp (.rel (-18)), 2⟩ d).regs = _ ∧ _
  rw [jumped.2.1, incremented.1, shifted.1, branch.2.1, compared.1,
      jumped.1, back, jumped.2.2.1, incremented.2.2.1, shifted.2.2.1,
      branch.2.2.1, compared.2.2.1, jumped.2.2.2]
  simp

/-- The return path writes the count, clears status and executes the return. -/
def finish (s : Cpu) : Cpu :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩, ⟨.jcc .b 9, 2⟩,
   ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.ret, 1⟩].foldl
     (fun state instruction => step instruction state) s

theorem finish_effect (s : Cpu) (running : s.ms = none)
    (done : s.regs.rdx.toNat < 128)
    (exitTarget : canonical (s.rip + 18#64) = true)
    (returnTarget : canonical ((s.mem.writeSize .q s.regs.rsi s.regs.rax).readSize .q s.regs.rsp) = true) :
    let t := finish s
    t.mem = s.mem.writeSize .q s.regs.rsi s.regs.rax ∧
    t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.rip = (s.mem.writeSize .q s.regs.rsi s.regs.rax).readSize .q s.regs.rsp ∧ t.ms = none := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
      a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 11#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagTrue : a.flags.cf = true := by simp [compared.2.2.2.2, done]
  simp only [flagTrue, if_true] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 11#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have stored := store_effect b branch.2.2.2
  let c := step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ b
  change c.mem = b.mem.writeSize .q b.regs.rsi b.regs.rax ∧ c.rip = b.rip + 3#64 ∧
      c.regs = b.regs ∧ c.ms = none at stored
  have zeroed := zero_effect c stored.2.2.2
  let d := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ c
  change d.regs = { c.regs with rax := 0 } ∧ d.rip = c.rip + 2#64 ∧
      d.mem = c.mem ∧ d.ms = none at zeroed
  have target : canonical (d.mem.readSize .q d.regs.rsp) = true := by
    simpa [zeroed.1, zeroed.2.2.1, stored.1, stored.2.2.1, branch.2.1,
      branch.2.2.1, compared.1, compared.2.2.1] using returnTarget
  have returned := return_effect d zeroed.2.2.2 target
  change (step ⟨.ret, 1⟩ d).mem = _ ∧ _
  rw [returned.2.1, returned.2.2.1, returned.1, returned.2.2.2,
      zeroed.1, zeroed.2.2.1, stored.1, stored.2.2.1,
      branch.2.1, branch.2.2.1, compared.1, compared.2.2.1]
  simp

/-- The return path preserves all registers other than the status and stack pointer. -/
theorem finish_regs (s : Cpu) (running : s.ms = none)
    (done : s.regs.rdx.toNat < 128)
    (exitTarget : canonical (s.rip + 18#64) = true)
    (returnTarget : canonical ((s.mem.writeSize .q s.regs.rsi s.regs.rax).readSize .q s.regs.rsp) = true) :
    (finish s).regs = { s.regs with rax := 0, rsp := s.regs.rsp + 8 } := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
      a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have branchTarget : canonical (a.rip + 11#64) = true := by
    simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 branchTarget
  have flagTrue : a.flags.cf = true := by simp [compared.2.2.2.2, done]
  simp only [flagTrue, if_true] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 11#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have stored := store_effect b branch.2.2.2
  let c := step ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩ b
  change c.mem = b.mem.writeSize .q b.regs.rsi b.regs.rax ∧ c.rip = b.rip + 3#64 ∧
      c.regs = b.regs ∧ c.ms = none at stored
  have zeroed := zero_effect c stored.2.2.2
  let d := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ c
  change d.regs = { c.regs with rax := 0 } ∧ d.rip = c.rip + 2#64 ∧
      d.mem = c.mem ∧ d.ms = none at zeroed
  have target : canonical (d.mem.readSize .q d.regs.rsp) = true := by
    simpa [zeroed.1, zeroed.2.2.1, stored.1, stored.2.2.1, branch.2.1,
      branch.2.2.1, compared.1, compared.2.2.1] using returnTarget
  have returned := return_effect d zeroed.2.2.2 target
  change (step ⟨.ret, 1⟩ d).regs = _
  rw [returned.2.2.1, zeroed.1, stored.2.2.1, branch.2.1, compared.1]

/-- The output write leaves the stack return address unchanged. A later ABI
    refinement must derive this from byte separation and valid address ranges. -/
def StableReturn (s : Cpu) : Prop :=
  ∀ value, (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp =
    s.mem.readSize .q s.regs.rsp

/-- Disjointness is bytewise even at the edge of the 64-bit address space. -/
def ReturnDisjoint (s : Cpu) : Prop :=
  ∀ i < 8, ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j

/-- This byte-frame lemma follows the shared asm-discv5 memory proof. -/
theorem writeN_outside (m : Mem) (base addr value : BitVec 64) (n : Nat)
    (outside : ∀ i < n, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read addr = m.read addr := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have head : addr ≠ base := by simpa using outside 0 (by omega)
    unfold Mem.writeN
    rw [ih, Mem.read_write_ne _ _ _ _ head]
    intro i hi
    rw [BitVec.add_assoc]
    change addr ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact outside _ (by omega)

/-- A disjoint output write preserves every fetched code byte. -/
theorem preserve_image_writeN {base : Val} {m : Mem} (loaded : ImageLoaded base m)
    (p v : Val) (n : Nat)
    (apart : ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeN p v n) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  apply Eq.trans _ loaded
  apply List.map_congr_left
  intro i hi
  have inImage : i < image.length := by simpa using hi
  rw [writeN_outside m p (base + BitVec.ofNat 64 i) v n (apart i inImage)]

/-- The terminating compare, store, status clear and return all fetch the image. -/
theorem finish_steps (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (atLoop : s.rip = base + 8#64)
    (done : s.regs.rdx.toNat < 128) (exitTarget : canonical (s.rip + 18#64) = true)
    (apart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    Runs base 5 s (finish s) := by
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have target : canonical (a.rip + 11#64) = true := by simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 target
  have flagTrue : a.flags.cf = true := by simp [compared.2.2.2.2, done]
  simp only [flagTrue, if_true] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 11#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have stored := store_effect b branch.2.2.2
  let c := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ b
  change c.mem = b.mem.writeSize .q b.regs.rsi b.regs.rax ∧ c.rip = b.rip + 3#64 ∧ c.regs = b.regs ∧ c.ms = none at stored
  have zeroed := zero_effect c stored.2.2.2
  let d := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ c
  change d.regs = {c.regs with rax := 0} ∧ d.rip = c.rip + 2#64 ∧ d.mem = c.mem ∧ d.ms = none at zeroed
  have liveA : ImageLoaded base a.mem := (congrArg (ImageLoaded base) compared.2.2.1).mpr loaded
  have liveB : ImageLoaded base b.mem := (congrArg (ImageLoaded base) branch.2.2.1).mpr liveA
  have liveC : ImageLoaded base c.mem := by
    rw [stored.1, branch.2.1, compared.1]
    change ImageLoaded base (b.mem.writeN s.regs.rsi s.regs.rax 8)
    exact preserve_image_writeN liveB s.regs.rsi s.regs.rax 8 apart
  have liveD : ImageLoaded base d.mem := (congrArg (ImageLoaded base) zeroed.2.2.1).mpr liveC
  have pcA : a.rip = base + BitVec.ofNat 64 offsets[3] := by simp [compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcB : b.rip = base + BitVec.ofNat 64 offsets[7] := by simp [branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcC : c.rip = base + BitVec.ofNat 64 offsets[8] := by simp [stored.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcD : d.rip = base + BitVec.ofNat 64 offsets[9] := by simp [zeroed.2.1, stored.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have f2 := fetch_site base s 2 (by decide) loaded (by simpa [offsets] using atLoop)
  have f3 := fetch_site base a 3 (by decide) liveA pcA
  have f7 := fetch_site base b 7 (by decide) liveB pcB
  have f8 := fetch_site base c 8 (by decide) liveC pcC
  have f9 := fetch_site base d 9 (by decide) liveD pcD
  change Runs base 5 s (step ⟨.ret, 1⟩ d)
  exact .step running f2 (.step compared.2.2.2.1 f3 (.step branch.2.2.2 f7
    (.step stored.2.2.2 f8 (.step zeroed.2.2.2 f9 (.refl _)))))

/-- The terminating path writes the output and reads the caller return address. -/
def finishTrace (base output stack : Val) : List Observation :=
  [⟨base + 8, 7, none, none⟩, ⟨base + 15, 2, none, none⟩,
   ⟨base + 26, 3, none, some (output, 8)⟩, ⟨base + 29, 2, none, none⟩,
   ⟨base + 31, 1, some (stack, 8), none⟩]

theorem finish_trace (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (atLoop : s.rip = base + 8#64)
    (done : s.regs.rdx.toNat < 128) (exitTarget : canonical (s.rip + 18#64) = true)
    (apart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    Retires base s (finishTrace base s.regs.rsi s.regs.rsp) (finish s) := by
  let a := step ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩ s
  have compared := compare_effect s running
  change a.regs = s.regs ∧ a.rip = s.rip + 7#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
    a.flags.cf = decide (s.regs.rdx.toNat < 128) at compared
  have target : canonical (a.rip + 11#64) = true := by simpa [compared.2.1, BitVec.add_assoc] using exitTarget
  have branch := branch_effect a compared.2.2.2.1 target
  have flagTrue : a.flags.cf = true := by simp [compared.2.2.2.2, done]
  simp only [flagTrue, if_true] at branch
  let b := step ⟨.jcc .b 9, 2⟩ a
  change b.rip = a.rip + 11#64 ∧ b.regs = a.regs ∧ b.mem = a.mem ∧ b.ms = none at branch
  have stored := store_effect b branch.2.2.2
  let c := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ b
  change c.mem = b.mem.writeSize .q b.regs.rsi b.regs.rax ∧ c.rip = b.rip + 3#64 ∧ c.regs = b.regs ∧ c.ms = none at stored
  have zeroed := zero_effect c stored.2.2.2
  let d := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ c
  change d.regs = {c.regs with rax := 0} ∧ d.rip = c.rip + 2#64 ∧ d.mem = c.mem ∧ d.ms = none at zeroed
  have liveA : ImageLoaded base a.mem := (congrArg (ImageLoaded base) compared.2.2.1).mpr loaded
  have liveB : ImageLoaded base b.mem := (congrArg (ImageLoaded base) branch.2.2.1).mpr liveA
  have liveC : ImageLoaded base c.mem := by
    rw [stored.1, branch.2.1, compared.1]
    change ImageLoaded base (b.mem.writeN s.regs.rsi s.regs.rax 8)
    exact preserve_image_writeN liveB s.regs.rsi s.regs.rax 8 apart
  have liveD : ImageLoaded base d.mem := (congrArg (ImageLoaded base) zeroed.2.2.1).mpr liveC
  have pcA : a.rip = base + BitVec.ofNat 64 offsets[3] := by simp [compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcB : b.rip = base + BitVec.ofNat 64 offsets[7] := by simp [branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcC : c.rip = base + BitVec.ofNat 64 offsets[8] := by simp [stored.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have pcD : d.rip = base + BitVec.ofNat 64 offsets[9] := by simp [zeroed.2.1, stored.2.1, branch.1, compared.2.1, atLoop, offsets, BitVec.add_assoc]
  have f2 := fetch_site base s 2 (by decide) loaded (by simpa [offsets] using atLoop)
  have f3 := fetch_site base a 3 (by decide) liveA pcA
  have f7 := fetch_site base b 7 (by decide) liveB pcB
  have f8 := fetch_site base c 8 (by decide) liveC pcC
  have f9 := fetch_site base d 9 (by decide) liveD pcD
  change Retires base s _ (step ⟨.ret, 1⟩ d)
  have result := Retires.next running f2 (Retires.next compared.2.2.2.1 f3 (Retires.next branch.2.2.2 f7
    (Retires.next stored.2.2.2 f8 (Retires.next zeroed.2.2.2 f9 (Retires.done _)))))
  change Retires base s [observe s ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩,
    observe a ⟨.jcc .b 9, 2⟩, observe b ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩,
    observe c ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, observe d ⟨.ret, 1⟩] _ at result
  have oa : observe a ⟨.jcc .b 9, 2⟩ = ⟨base + 15, 2, none, none⟩ := by simp [observe, pcA, offsets]
  have ob : observe b ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ = ⟨base + 26, 3, none, some (s.regs.rsi, 8)⟩ := by
    simp [observe, pcB, offsets, Ea.addr, Ea.offset, Regs.get, branch.2.1, compared.1]
  have oc : observe c ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨base + 29, 2, none, none⟩ := by simp [observe, pcC, offsets]
  have od : observe d ⟨.ret, 1⟩ = ⟨base + 31, 1, some (s.regs.rsp, 8), none⟩ := by
    simp [observe, pcD, offsets, zeroed.1, stored.2.2.1, branch.2.1, compared.1]
  rw [oa, ob, oc, od] at result
  simpa only [finishTrace, observe, atLoop] using result

theorem stableReturn_of_disjoint (s : Cpu) (disjoint : ReturnDisjoint s) : StableReturn s := by
  intro value
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  apply writeN_outside
  intro j hj
  exact disjoint i hi j hj

def runLoop : Nat → Cpu → Option Cpu
  | 0, _ => none
  | fuel + 1, s =>
    if s.regs.rdx.toNat < 128 then some (finish s)
    else runLoop fuel (iteration s)

theorem Runs.append {base : Val} {s t u : Cpu} {a b : Nat}
    (first : Runs base a s t) (second : Runs base b t u) : Runs base (a + b) s u := by
  induction first with
  | refl => simpa using second
  | step running fetched rest ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Runs.step running fetched (ih second))

theorem Retires.append {base : Val} {s t u : Cpu} {a b : List Observation}
    (first : Retires base s a t) (second : Retires base t b u) : Retires base s (a ++ b) u := by
  induction first with
  | done => simpa using second
  | next running fetched rest ih => exact .next running fetched (ih second)

/-- Exact fetched trace of the loop and final output and return accesses. -/
theorem runLoop_trace (base : Val) (fuel : Nat) (s final : Cpu)
    (run : runLoop fuel s = some final) (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (atLoop : s.rip = base + 8#64) (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 18#64) = true)
    (apart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    Retires base s ((List.replicate (lengthAux s.regs.rdx.toNat fuel - 1) (iterationTrace base)).flatten ++
      finishTrace base s.regs.rsi s.regs.rsp) final := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : s.regs.rdx.toNat < 128
    · have eq : finish s = final := by simpa [runLoop, done] using run
      rw [← eq]
      simpa [lengthAux, done] using finish_trace base s loaded running atLoop done exitTarget apart
    · have more : 128 ≤ s.regs.rdx.toNat := by omega
      have effect := iteration_effect s running more loopTarget exitTarget
      have nextRun : runLoop fuel (iteration s) = some final := by simpa [runLoop, done] using run
      have nextLoaded : ImageLoaded base (iteration s).mem := by simpa [effect.2.2.1] using loaded
      have nextPC : (iteration s).rip = base + 8#64 := by simpa [effect.2.1] using atLoop
      have nextLoop : canonical (iteration s).rip = true := by simpa [effect.2.1] using loopTarget
      have nextExit : canonical ((iteration s).rip + 18#64) = true := by simpa [effect.2.1] using exitTarget
      have nextApart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ (iteration s).regs.rsi + BitVec.ofNat 64 j := by
        simpa [effect.1] using apart
      have reduced : (iteration s).regs.rdx.toNat = s.regs.rdx.toNat / 128 := by
        rw [effect.1]
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have positive : 0 < fuel := by
        cases fuel with
        | zero => simp [runLoop] at nextRun
        | succ n => omega
      have pos := lengthAux_pos fuel (s.regs.rdx.toNat / 128) positive
      have tail := ih (iteration s) nextRun nextLoaded effect.2.2.2 nextPC nextLoop nextExit nextApart
      rw [reduced, effect.1] at tail
      have joined := (iteration_trace base s loaded running atLoop more exitTarget).append tail
      have arith : 1 + lengthAux (s.regs.rdx.toNat / 128) fuel - 1 =
          Nat.succ (lengthAux (s.regs.rdx.toNat / 128) fuel - 1) := by omega
      simpa [lengthAux, done, arith, List.replicate_succ, List.flatten_cons, List.append_assoc] using joined

/-- A successful bounded x86 loop is a fetched execution from the image. -/
theorem runLoop_steps (base : Val) (fuel : Nat) (s final : Cpu)
    (run : runLoop fuel s = some final) (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (atLoop : s.rip = base + 8#64) (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 18#64) = true)
    (apart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    ∃ n, n ≤ 5 * fuel ∧ Runs base n s final := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : s.regs.rdx.toNat < 128
    · have eq : finish s = final := by simpa [runLoop, done] using run
      rw [← eq]
      exact ⟨5, by omega, finish_steps base s loaded running atLoop done exitTarget apart⟩
    · have more : 128 ≤ s.regs.rdx.toNat := by omega
      have effect := iteration_effect s running more loopTarget exitTarget
      have nextRun : runLoop fuel (iteration s) = some final := by simpa [runLoop, done] using run
      have nextLoaded : ImageLoaded base (iteration s).mem := by simpa [effect.2.2.1] using loaded
      have nextPC : (iteration s).rip = base + 8#64 := by simpa [effect.2.1] using atLoop
      have nextLoop : canonical (iteration s).rip = true := by simpa [effect.2.1] using loopTarget
      have nextExit : canonical ((iteration s).rip + 18#64) = true := by simpa [effect.2.1] using exitTarget
      have nextApart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ (iteration s).regs.rsi + BitVec.ofNat 64 j := by
        simpa [effect.1] using apart
      obtain ⟨n, bounded, tail⟩ := ih (iteration s) nextRun nextLoaded effect.2.2.2 nextPC nextLoop nextExit nextApart
      exact ⟨5 + n, by omega, (iteration_steps base s loaded running atLoop more exitTarget).append tail⟩

theorem runLoop_effect (fuel : Nat) (s : Cpu) (positive : 0 < fuel)
    (bound : s.regs.rdx.toNat < 128 ^ fuel) (running : s.ms = none)
    (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 18#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (stable : StableReturn s) :
    ∃ final, runLoop fuel s = some final ∧
      final.mem = s.mem.writeSize .q s.regs.rsi
        (s.regs.rax + BitVec.ofNat 64 (lengthAux s.regs.rdx.toNat fuel - 1)) ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    by_cases done : s.regs.rdx.toNat < 128
    · have ret : canonical ((s.mem.writeSize .q s.regs.rsi s.regs.rax).readSize .q s.regs.rsp) = true := by
        rw [stable]
        exact returnTarget
      have effect := finish_effect s running done exitTarget ret
      refine ⟨finish s, ?_, ?_⟩
      · simp [runLoop, done]
      · rw [stable] at effect
        simpa only [lengthAux, done, if_true, Nat.sub_self, BitVec.add_zero] using effect
    · have more : 128 ≤ s.regs.rdx.toNat := by omega
      have effect := iteration_effect s running more loopTarget exitTarget
      have reduced : (iteration s).regs.rdx.toNat = s.regs.rdx.toNat / 128 := by
        rw [effect.1]
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have fuelPositive : 0 < fuel := by
        cases fuel with
        | zero => simp at bound; omega
        | succ n => omega
      have smaller : (iteration s).regs.rdx.toNat < 128 ^ fuel := by
        rw [reduced]
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).2
        simpa [Nat.pow_succ, Nat.mul_comm] using bound
      have stableNext : StableReturn (iteration s) := by
        simpa [StableReturn, effect.1, effect.2.2.1] using stable
      have loopNext : canonical (iteration s).rip = true := by simpa [effect.2.1] using loopTarget
      have exitNext : canonical ((iteration s).rip + 18#64) = true := by simpa [effect.2.1] using exitTarget
      have returnNext : canonical ((iteration s).mem.readSize .q (iteration s).regs.rsp) = true := by
        simpa [effect.1, effect.2.2.1] using returnTarget
      obtain ⟨final, run, output, status, stack, pc, state⟩ :=
        ih (iteration s) fuelPositive smaller effect.2.2.2 loopNext exitNext returnNext stableNext
      refine ⟨final, ?_, ?_⟩
      · simpa [runLoop, done] using run
      · refine ⟨?_, status, ?_, ?_, state⟩
        · rw [output, reduced, effect.1, effect.2.2.1]
          simp only [lengthAux, done, if_false]
          have pos := lengthAux_pos fuel (s.regs.rdx.toNat / 128) fuelPositive
          have arith : 1 + lengthAux (s.regs.rdx.toNat / 128) fuel - 1 =
              1 + (lengthAux (s.regs.rdx.toNat / 128) fuel - 1) := by omega
          rw [arith, BitVec.ofNat_add]
          simp [BitVec.add_assoc]
        · simpa [effect.1] using stack
        · simpa [effect.1, effect.2.2.1] using pc

/-- Registers preserved by both the System V and Windows x86-64 ABIs. -/
def Preserved (a b : Regs) : Prop :=
  a.rbx = b.rbx ∧ a.rbp = b.rbp ∧ a.r12 = b.r12 ∧ a.r13 = b.r13 ∧
  a.r14 = b.r14 ∧ a.r15 = b.r15 ∧ a.rdi = b.rdi ∧ a.rsi = b.rsi

/-- Every successful loop preserves the nonvolatile registers. -/
theorem runLoop_preserved (fuel : Nat) (s final : Cpu)
    (run : runLoop fuel s = some final) (running : s.ms = none)
    (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 18#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (stable : StableReturn s) : Preserved final.regs s.regs := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : s.regs.rdx.toNat < 128
    · have eq : finish s = final := by simpa [runLoop, done] using run
      have target : canonical ((s.mem.writeSize .q s.regs.rsi s.regs.rax).readSize .q s.regs.rsp) = true := by
        rw [stable]
        exact returnTarget
      have regs := finish_regs s running done exitTarget target
      rw [← eq, regs]
      simp [Preserved]
    · have more : 128 ≤ s.regs.rdx.toNat := by omega
      have effect := iteration_effect s running more loopTarget exitTarget
      have nextRun : runLoop fuel (iteration s) = some final := by simpa [runLoop, done] using run
      have nextLoop : canonical (iteration s).rip = true := by simpa [effect.2.1] using loopTarget
      have nextExit : canonical ((iteration s).rip + 18#64) = true := by simpa [effect.2.1] using exitTarget
      have nextReturn : canonical ((iteration s).mem.readSize .q (iteration s).regs.rsp) = true := by
        simpa [effect.1, effect.2.2.1] using returnTarget
      have nextStable : StableReturn (iteration s) := by simpa [StableReturn, effect.1, effect.2.2.1] using stable
      have result := ih (iteration s) nextRun effect.2.2.2 nextLoop nextExit nextReturn nextStable
      simpa [Preserved, effect.1] using result

/-- Executes the decoded entry load and initialization, then the loop. -/
def invoke (s : Cpu) : Option Cpu :=
  runLoop 10 (step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
    (step ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩ s))

/-- Instruction-evaluation refinement to EthLib for all 64-bit inputs. Fetch,
    byte-separation derivation, and final artifact identity remain separate. -/
theorem invoke_effect (s : Cpu) (running : s.ms = none)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (stable : StableReturn s) :
    ∃ final, invoke s = some final ∧
      final.mem = s.mem.writeSize .q s.regs.rsi
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)))) ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none := by
  unfold invoke
  let a := step ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩ s
  have loaded := load_effect s running
  change a.regs = { s.regs with rdx := s.mem.readSize .q s.regs.rdi } ∧
      a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at loaded
  have initialized := initialize_effect a loaded.2.2.2
  let initial := step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ a
  change initial.regs = { a.regs with rax := 1 } ∧ initial.rip = a.rip + 5#64 ∧
      initial.mem = a.mem ∧ initial.ms = none at initialized
  have stableInitial : StableReturn initial := by
    simpa [StableReturn, initialized.1, initialized.2.2.1, loaded.1, loaded.2.2.1] using stable
  have loopInitial : canonical initial.rip = true := by
    simpa [initialized.2.1, loaded.2.1, BitVec.add_assoc] using loopTarget
  have exitInitial : canonical (initial.rip + 18#64) = true := by
    simpa [initialized.2.1, loaded.2.1, BitVec.add_assoc] using exitTarget
  have returnInitial : canonical (initial.mem.readSize .q initial.regs.rsp) = true := by
    simpa [initialized.1, initialized.2.2.1, loaded.1, loaded.2.2.1] using returnTarget
  have bound : initial.regs.rdx.toNat < 128 ^ 10 := by
    have range := initial.regs.rdx.isLt
    omega
  obtain ⟨final, run, output, status, stack, pc, state⟩ :=
    runLoop_effect 10 initial (by decide) bound initialized.2.2.2 loopInitial exitInitial returnInitial stableInitial
  refine ⟨final, run, ?_, status, ?_, ?_, state⟩
  · rw [output, initialized.1, initialized.2.2.1, loaded.1, loaded.2.2.1]
    simp only
    rw [reference_eq_lengthAux]
    have nonzero := lengthAux_pos 10 (s.mem.readSize .q s.regs.rdi).toNat (by decide)
    change s.mem.writeSize .q s.regs.rsi
      (BitVec.ofNat 64 1 + BitVec.ofNat 64 (lengthAux (s.mem.readSize .q s.regs.rdi).toNat 10 - 1)) =
      s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (lengthAux (s.mem.readSize .q s.regs.rdi).toNat 10))
    rw [← BitVec.ofNat_add]
    have arith : 1 + (lengthAux (s.mem.readSize .q s.regs.rdi).toNat 10 - 1) =
        lengthAux (s.mem.readSize .q s.regs.rdi).toNat 10 := by omega
    rw [arith]
  · simpa [initialized.1, loaded.1] using stack
  · simpa [initialized.1, initialized.2.2.1, loaded.1, loaded.2.2.1] using pc

/-- The successful invocation preserves the nonvolatile register set. -/
theorem invoke_preserved (s final : Cpu) (run : invoke s = some final)
    (running : s.ms = none)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (stable : StableReturn s) : Preserved final.regs s.regs := by
  let a := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
  let initial := step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ a
  have first := load_effect s running
  change a.regs = _ ∧ a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at first
  have second := initialize_effect a first.2.2.2
  change initial.regs = _ ∧ initial.rip = a.rip + 5#64 ∧ initial.mem = a.mem ∧ initial.ms = none at second
  have loop : canonical initial.rip = true := by simpa [second.2.1, first.2.1, BitVec.add_assoc] using loopTarget
  have exit : canonical (initial.rip + 18#64) = true := by simpa [second.2.1, first.2.1, BitVec.add_assoc] using exitTarget
  have ret : canonical (initial.mem.readSize .q initial.regs.rsp) = true := by simpa [second.1, second.2.2.1, first.1, first.2.2.1] using returnTarget
  have stableInitial : StableReturn initial := by simpa [StableReturn, second.1, second.2.2.1, first.1, first.2.2.1] using stable
  have result := runLoop_preserved 10 initial final (show runLoop 10 initial = some final from run)
    second.2.2.2 loop exit ret stableInitial
  simpa [Preserved, second.1, first.1] using result

/-- The complete architectural trace depends only on public addresses and the input value. -/
def callTrace (base : Val) (s : Cpu) : List Observation :=
  [⟨base, 3, some (s.regs.rdi, 8), none⟩, ⟨base + 3, 5, none, none⟩] ++
  (List.replicate (reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)) - 1)
    (iterationTrace base)).flatten ++ finishTrace base s.regs.rsi s.regs.rsp

theorem invoke_trace (base : Val) (s final : Cpu) (run : invoke s = some final)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (apart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    Retires base s (callTrace base s) final := by
  let a := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
  let initial := step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ a
  have first := load_effect s running
  change a.regs = _ ∧ a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at first
  have second := initialize_effect a first.2.2.2
  change initial.regs = _ ∧ initial.rip = a.rip + 5#64 ∧ initial.mem = a.mem ∧ initial.ms = none at second
  have live : ImageLoaded base initial.mem := by simpa [second.2.2.1, first.2.2.1] using loaded
  have pc : initial.rip = base + 8#64 := by simp [second.2.1, first.2.1, entry, BitVec.add_assoc]
  have loop : canonical initial.rip = true := by simpa [second.2.1, first.2.1, BitVec.add_assoc] using loopTarget
  have exit : canonical (initial.rip + 18#64) = true := by simpa [second.2.1, first.2.1, BitVec.add_assoc] using exitTarget
  have separate : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ initial.regs.rsi + BitVec.ofNat 64 j := by
    simpa [second.1, first.1] using apart
  have tail := runLoop_trace base 10 initial final (show runLoop 10 initial = some final from run)
    live second.2.2.2 pc loop exit separate
  have joined := (enter_trace base s loaded running entry).append tail
  simpa [callTrace, reference_eq_lengthAux, second.1, first.1, List.append_assoc] using joined

/-- The x86 invocation theorem with byte-disjoint output and return word. -/
theorem invoke_effect_disjoint (s : Cpu) (running : s.ms = none)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (disjoint : ReturnDisjoint s) :
    ∃ final, invoke s = some final ∧
      final.mem = s.mem.writeSize .q s.regs.rsi
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)))) ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none :=
  invoke_effect s running loopTarget exitTarget returnTarget (stableReturn_of_disjoint s disjoint)

/-- Any successful invocation is a bounded sequence of fetched model steps. -/
theorem invoke_steps (base : Val) (s final : Cpu) (run : invoke s = some final)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (apart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    ∃ n, n ≤ 52 ∧ Runs base n s final := by
  let a := step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩ s
  let initial := step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ a
  have first := load_effect s running
  change a.regs = _ ∧ a.rip = s.rip + 3#64 ∧ a.mem = s.mem ∧ a.ms = none at first
  have second := initialize_effect a first.2.2.2
  change initial.regs = _ ∧ initial.rip = a.rip + 5#64 ∧ initial.mem = a.mem ∧ initial.ms = none at second
  have live : ImageLoaded base initial.mem := by simpa [second.2.2.1, first.2.2.1] using loaded
  have pc : initial.rip = base + 8#64 := by simp [second.2.1, first.2.1, entry, BitVec.add_assoc]
  have loop : canonical initial.rip = true := by simpa [second.2.1, first.2.1, BitVec.add_assoc] using loopTarget
  have exit : canonical (initial.rip + 18#64) = true := by simpa [second.2.1, first.2.1, BitVec.add_assoc] using exitTarget
  have separate : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ initial.regs.rsi + BitVec.ofNat 64 j := by
    simpa [second.1, first.1] using apart
  obtain ⟨n, bound, tail⟩ := runLoop_steps base 10 initial final (show runLoop 10 initial = some final from run)
    live second.2.2.2 pc loop exit separate
  exact ⟨2 + n, by omega, (enter_steps base s loaded running entry).append tail⟩

/-- Complete fetched instruction refinement to the pinned EthLib reference. -/
theorem invoke_refinement (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (returnSeparate : ReturnDisjoint s)
    (codeSeparate : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    ∃ final n, n ≤ 52 ∧ Runs base n s final ∧
      final.mem = s.mem.writeSize .q s.regs.rsi
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)))) ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none := by
  obtain ⟨final, run, output, status, stack, ret, fault⟩ :=
    invoke_effect_disjoint s running loopTarget exitTarget returnTarget returnSeparate
  obtain ⟨n, bound, steps⟩ := invoke_steps base s final run loaded running entry loopTarget exitTarget codeSeparate
  exact ⟨final, n, bound, steps, output, status, stack, ret, fault⟩

/-- A fetched run ending outside the instruction image stops on its first return. -/
theorem Runs.toReplay {base stop : Val} {n : Nat} {s t : Cpu} (run : Runs base n s t)
    (outside : (stop - base).toNat ∉ offsets) (returned : t.rip = stop) :
    ∃ trace, trace.length = n ∧ Replay base stop s trace t := by
  induction run with
  | refl state => exact ⟨[], rfl, .done state returned⟩
  | @step state final instr count running fetched rest ih =>
    have before : state.rip ≠ stop := by
      intro hit
      have impossible : fetch base state = none := by
        unfold fetch
        rw [hit, if_neg outside]
      rw [impossible] at fetched
      contradiction
    obtain ⟨trace, length, replay⟩ := ih returned
    refine ⟨observe state instr :: trace, ?_, .next running before fetched replay⟩
    simp [length]

/-- Fetched execution reaches the return address for the first time within 52 steps. -/
theorem invoke_refinement_trace (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (entry : s.rip = base)
    (loopTarget : canonical (s.rip + 8#64) = true)
    (exitTarget : canonical (s.rip + 26#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (returnSeparate : ReturnDisjoint s)
    (codeSeparate : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (returnOutside : (s.mem.readSize .q s.regs.rsp - base).toNat ∉ offsets) :
    ∃ final trace, trace.length ≤ 52 ∧ Replay base (s.mem.readSize .q s.regs.rsp) s trace final ∧
      Retires base s (callTrace base s) final ∧
      final.mem = s.mem.writeSize .q s.regs.rsi
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi)))) ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧ Preserved final.regs s.regs ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none := by
  obtain ⟨final, run, output, status, stack, ret, fault⟩ :=
    invoke_effect_disjoint s running loopTarget exitTarget returnTarget returnSeparate
  have preserved := invoke_preserved s final run running loopTarget exitTarget returnTarget
    (stableReturn_of_disjoint s returnSeparate)
  obtain ⟨n, bound, steps⟩ := invoke_steps base s final run loaded running entry loopTarget exitTarget codeSeparate
  obtain ⟨trace, length, replay⟩ := steps.toReplay returnOutside ret
  have exactTrace := invoke_trace base s final run loaded running entry loopTarget exitTarget codeSeparate
  exact ⟨final, trace, by omega, replay, exactTrace, output, status, stack, preserved, ret, fault⟩

/-- Equal public input and addresses induce the same complete architectural trace. -/
theorem callTrace_public (base : Val) (s t : Cpu)
    (input : s.regs.rdi = t.regs.rdi) (output : s.regs.rsi = t.regs.rsi)
    (stack : s.regs.rsp = t.regs.rsp)
    (value : s.mem.readSize .q s.regs.rdi = t.mem.readSize .q t.regs.rdi) :
    callTrace base s = callTrace base t := by
  unfold callTrace
  rw [value, input, output, stack]

end Libp2p.VarintLength.X86_64
