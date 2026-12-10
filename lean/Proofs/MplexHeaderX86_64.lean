import Models.MplexHeaderX86_64
import Equal.VarintPutX86_64
import Proofs.MplexHeader

namespace Libp2p.MplexHeader.X86_64
open X86

private theorem and_full (v : Val) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem spill (s : Cpu) (running : s.ms = none) (reg : GPR) (disp : Val) (width : Nat) :
    let after := step ⟨.mov .q (.mem {base := some .rsp, disp}) (.reg reg), width⟩ s
    after.mem = s.mem.writeSize .q (s.regs.rsp + disp) (s.regs.get reg) ∧
    after.regs = s.regs ∧ after.rip = s.rip + BitVec.ofNat 64 width ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem reload (s : Cpu) (running : s.ms = none) (reg : GPR) (disp : Val) (width : Nat) :
    let after := step ⟨.mov .q (.reg reg) (.mem {base := some .rsp, disp}), width⟩ s
    after.regs = s.regs.set reg (s.mem.readSize .q (s.regs.rsp + disp)) ∧
    after.mem = s.mem ∧ after.rip = s.rip + BitVec.ofNat 64 width ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.writeView]

set_option linter.unusedSimpArgs false in
theorem call_effect (s : Cpu) (running : s.ms = none) (disp : Val)
    (target : canonical (s.rip + 5#64 + disp) = true) :
    let after := step ⟨.call (.rel disp), 5⟩ s
    after.rip = s.rip + 5#64 + disp ∧ after.regs = {s.regs with rsp := s.regs.rsp - 8#64} ∧
    after.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) ∧
    after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.push, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, target, Value.writeView, Value.trunc, Size.mask]

set_option linter.unusedSimpArgs false in
theorem add_effect (s : Cpu) (running : s.ms = none) (reg : GPR) (value : Val) :
    let after := step ⟨.bin .add .q (.reg reg) (.imm value), 4⟩ s
    after.regs = s.regs.set reg (s.regs.get reg + value) ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.add, Flags.addResult, Value.writeView, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem sub_stack (s : Cpu) (running : s.ms = none) :
    let after := step instructions[0]! s
    after.regs = {s.regs with rsp := s.regs.rsp - 24#64} ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none := by
  change let after := step ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ s
    after.regs = {s.regs with rsp := s.regs.rsp - 24#64} ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, and_full]

theorem spill_input (s : Cpu) (running : s.ms = none) :
    let next := step instructions[1]! s
    next.mem = s.mem.writeSize .q s.regs.rsp s.regs.rdi ∧
      next.regs = s.regs ∧ next.rip = s.rip + 4#64 ∧ next.ms = none := by
  change let next := step ⟨.mov .q (.mem {base := some .rsp, disp := 0}) (.reg .rdi), 4⟩ s
    next.mem = s.mem.writeSize .q s.regs.rsp s.regs.rdi ∧
      next.regs = s.regs ∧ next.rip = s.rip + 4#64 ∧ next.ms = none
  have result := spill s running .rdi 0 4
  refine ⟨?_, result.2⟩
  rw [result.1]
  change s.mem.writeSize .q (s.regs.rsp + 0#64) s.regs.rdi = _
  rw [BitVec.add_zero]

theorem spill_output (s : Cpu) (running : s.ms = none) :
    let next := step instructions[2]! s
    next.mem = s.mem.writeSize .q (s.regs.rsp + 8#64) s.regs.rsi ∧
      next.regs = s.regs ∧ next.rip = s.rip + 5#64 ∧ next.ms = none :=
  spill s running .rsi 8 5

def advance (indices : List Nat) (s : Cpu) : Cpu :=
  indices.foldl (fun current i => step instructions[i]! current) s

def firstCall (s : Cpu) : Cpu := advance [0, 1, 2, 3] s

def privateStack (s : Cpu) : Val := s.regs.rsp - 32#64

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
theorem first_call_effect (base : Val) (s : Cpu) (atBase : s.rip = base)
    (running : s.ms = none) (target : canonical (writer base) = true) :
    let c := firstCall s
    c.rip = writer base ∧ c.ms = none ∧
      c.regs = {s.regs with rsp := privateStack s} ∧
      c.mem = ((s.mem.writeSize .q (s.regs.rsp - 24#64) s.regs.rdi).writeSize
        .q (s.regs.rsp - 24#64 + 8#64) s.regs.rsi).writeSize
        .q (privateStack s) (base + 18#64) := by
  let a := step instructions[0]! s
  have s0 : a.regs = {s.regs with rsp := s.regs.rsp - 24#64} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4#64 ∧ a.ms = none := sub_stack s running
  let b := step instructions[1]! a
  have s1' : b.mem = a.mem.writeSize .q a.regs.rsp a.regs.rdi ∧
      b.regs = a.regs ∧ b.rip = a.rip + 4#64 ∧ b.ms = none :=
    spill_input a s0.2.2.2
  let c := step instructions[2]! b
  have s2' : c.mem = b.mem.writeSize .q (b.regs.rsp + 8#64) b.regs.rsi ∧
      c.regs = b.regs ∧ c.rip = b.rip + 5#64 ∧ c.ms = none :=
    spill_output b s1'.2.2.2
  have next : c.rip + 5#64 = base + 18#64 := by
    rw [s2'.2.2.1, s1'.2.2.1, s0.2.2.1, atBase]
    simp only [BitVec.add_assoc]
    rfl
  have calleePC : c.rip + 5#64 + (-0x5f12) = writer base := by rw [next]; exact (call_targets base).1
  have targetPC : canonical (c.rip + 5#64 + (-0x5f12)) = true := by
    rw [calleePC]
    exact target
  have s3 := call_effect c s2'.2.2.2 (-0x5f12) targetPC
  change (step instructions[3]! c).rip = writer base ∧ (step instructions[3]! c).ms = none ∧ _ ∧ _
  refine ⟨s3.1.trans calleePC, s3.2.2.2, ?_, ?_⟩
  · change (step ⟨.call (.rel (-0x5f12)), 5⟩ c).regs = _
    rw [s3.2.1, s2'.2.1, s1'.2.1, s0.1]
    simp [privateStack, BitVec.sub_sub]
  · change (step ⟨.call (.rel (-0x5f12)), 5⟩ c).mem = _
    rw [s3.2.2.1, s2'.1, s1'.1, s0.2.1, next, s2'.2.1, s1'.2.1, s0.1]
    simp [privateStack, BitVec.sub_sub]

namespace Writer
open Libp2p.VarintPut.X86_64

theorem deterministic {base stop : Val} {s t u : Cpu} {first second : List Observation}
    (a : Replay base stop s first t) (b : Replay base stop s second u) : t = u := by
  induction a generalizing u second with
  | done s atStop =>
    cases b with
    | done => rfl
    | next _ beforeStop _ _ => contradiction
  | next _ beforeStop fetched _ ih =>
    cases b with
    | done _ atStop => contradiction
    | next _ _ fetched' rest =>
      have agree := Option.some.inj (fetched.symm.trans fetched')
      subst_vars
      exact ih rest

theorem call (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Run base s final ∧ final.regs.rax = 0 ∧ Output s final.mem ∧
      preservedRegs final.regs = preservedRegs s.regs ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
      (∀ event ∈ callTrace base s, Within (CallRead s) (Region s.regs.rsi 24) event) ∧
      (∀ a, ¬Region s.regs.rsi 24 a → final.mem.read a = s.mem.read a) ∧
      (callTrace base s).length ≤ 85 ∧ ambient final = ambient s := by
  obtain ⟨abi, run, regs, stack, ret, running⟩ := equal.abi base s entry
  obtain ⟨out, outRun, zero, result⟩ := equal.reference base s entry
  obtain ⟨mem, memRun, traceSafe, frame⟩ := equal.memorySafety base s entry
  obtain ⟨_, _, bound, _⟩ := equal.termination base s entry
  obtain ⟨eff, effRun, effects⟩ := equal.effects base s entry
  have outEq := deterministic outRun run
  have memEq := deterministic memRun run
  have effEq := deterministic effRun run
  subst out
  subst mem
  subst eff
  exact ⟨abi, run, zero, result, regs, stack, ret, running, traceSafe, frame, bound, effects⟩

end Writer
end Libp2p.MplexHeader.X86_64
