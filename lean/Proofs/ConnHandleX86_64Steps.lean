import Requirements.ConnHandleX86_64
import Proofs.MplexHeaderX86_64

namespace Libp2p.ConnHandle.X86_64

open X86
open MplexHeader.X86_64 (spill call_effect add_effect)

variable [placement : Placement]

set_option linter.unusedSimpArgs false in
omit placement in
theorem subtract (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.bin .sub .q (.reg .rsp) (.imm 56#64), 4⟩ s
    a.regs = {s.regs with rsp := s.regs.rsp - 56#64} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    BitVec.and_allOnes]
  have full (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
  rw [full, full]

set_option linter.unusedSimpArgs false in
omit placement in
theorem load_word (s : Cpu) (running : s.ms = none) (base : GPR) (disp : Val) (width : Nat) :
    let a := step ⟨.mov .q (.reg .rax) (.mem {base := some base, disp}), width⟩ s
    a.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.get base + disp)) ∧
      a.mem = s.mem ∧ a.rip = s.rip + BitVec.ofNat 64 width ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.writeView]

set_option linter.unusedSimpArgs false in
omit placement in
theorem scale_word (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.mov .q (.reg .rax) (.imm 0x1b1fb1fb2#64), 10⟩ s
    a.regs = s.regs.set .rax 0x1b1fb1fb2#64 ∧
      a.mem = s.mem ∧ a.rip = s.rip + 10#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Size.mask]

set_option linter.unusedSimpArgs false in
omit placement in
theorem set_descriptor (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ s
    a.regs = s.regs.set .rsi (s.regs.rsp + 32#64) ∧
      a.mem = s.mem ∧ a.rip = s.rip + 5#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

def afterSetup (s : Cpu) : Cpu :=
  (List.range 9).foldl (fun a i => step instructions[i]! a) s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem setup_effect {base : Val} {s : Cpu} (atBase : s.rip = base) (running : s.ms = none)
    (target : canonical (leaf base) = true)
    (tableRead : (s.mem.writeSize .q (descriptor s) (s.mem.readSize .q s.regs.rsi)).readSize .q
      (s.regs.rdi + 1296#64) = s.mem.readSize .q (s.regs.rdi + 1296#64)) :
    let t := afterSetup s
    t.rip = leaf base ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = descriptor s ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rsp = privateStack s ∧
      t.mem = ((((s.mem.writeSize .q (descriptor s) (s.mem.readSize .q s.regs.rsi)).writeSize
        .q (descriptor s + 8#64) (s.mem.readSize .q (s.regs.rdi + 1296#64))).writeSize
        .q (descriptor s + 16#64) 0x1b1fb1fb2#64).writeSize
        .q (privateStack s) (base + 49#64)) := by
  generalize state_a : step ⟨.bin .sub .q (.reg .rsp) (.imm 56#64), 4⟩ s = a
  have e0 : a.regs = {s.regs with rsp := frame s} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4#64 ∧ a.ms = none := by
    rw [← state_a]
    exact subtract s running
  generalize state_b : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0#64}), 3⟩ a = b
  have e1 : b.regs = a.regs.set .rax (a.mem.readSize .q (a.regs.rsi + 0#64)) ∧
      b.mem = a.mem ∧ b.rip = a.rip + 3#64 ∧ b.ms = none := by
    rw [← state_b]
    exact load_word a e0.2.2.2 .rsi 0#64 3
  generalize state_c : step ⟨.mov .q (.mem {base := some .rsp, disp := 32#64}) (.reg .rax), 5⟩ b = c
  have e2 : c.mem = b.mem.writeSize .q (b.regs.rsp + 32#64) b.regs.rax ∧
      c.regs = b.regs ∧ c.rip = b.rip + 5#64 ∧ c.ms = none := by
    rw [← state_c]
    exact spill b e1.2.2.2 .rax 32#64 5
  generalize state_d : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1296#64}), 7⟩ c = d
  have e3 : d.regs = c.regs.set .rax (c.mem.readSize .q (c.regs.rdi + 1296#64)) ∧
      d.mem = c.mem ∧ d.rip = c.rip + 7#64 ∧ d.ms = none := by
    rw [← state_d]
    exact load_word c e2.2.2.2 .rdi 1296#64 7
  generalize state_e : step ⟨.mov .q (.mem {base := some .rsp, disp := 40#64}) (.reg .rax), 5⟩ d = e
  have e4 : e.mem = d.mem.writeSize .q (d.regs.rsp + 40#64) d.regs.rax ∧
      e.regs = d.regs ∧ e.rip = d.rip + 5#64 ∧ e.ms = none := by
    rw [← state_e]
    exact spill d e3.2.2.2 .rax 40#64 5
  generalize state_f : step ⟨.mov .q (.reg .rax) (.imm 0x1b1fb1fb2#64), 10⟩ e = f
  have e5 : f.regs = e.regs.set .rax 0x1b1fb1fb2#64 ∧
      f.mem = e.mem ∧ f.rip = e.rip + 10#64 ∧ f.ms = none := by
    rw [← state_f]
    exact scale_word e e4.2.2.2
  generalize state_g : step ⟨.mov .q (.mem {base := some .rsp, disp := 48#64}) (.reg .rax), 5⟩ f = g
  have e6 : g.mem = f.mem.writeSize .q (f.regs.rsp + 48#64) f.regs.rax ∧
      g.regs = f.regs ∧ g.rip = f.rip + 5#64 ∧ g.ms = none := by
    rw [← state_g]
    exact spill f e5.2.2.2 .rax 48#64 5
  generalize state_h : step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ g = h
  have e7 : h.regs = g.regs.set .rsi (g.regs.rsp + 32#64) ∧
      h.mem = g.mem ∧ h.rip = g.rip + 5#64 ∧ h.ms = none := by
    rw [← state_h]
    exact set_descriptor g e6.2.2.2
  have returnPC : h.rip + 5#64 = base + 49#64 := by
    rw [e7.2.2.1, e6.2.2.1, e5.2.2.1, e4.2.2.1, e3.2.2.1, e2.2.2.1, e1.2.2.1,
      e0.2.2.1, atBase]
    simp only [BitVec.add_assoc]
    rfl
  have called : h.rip + 5#64 + callDelta = leaf base := by rw [returnPC, call_target]
  have canCall : canonical (h.rip + 5#64 + callDelta) = true := called ▸ target
  have e8 := call_effect h e7.2.2.2 callDelta canCall
  have unfoldSetup : afterSetup s = step ⟨.call (.rel callDelta), 5⟩ h := by
    unfold afterSetup
    change step ⟨.call (.rel callDelta), 5⟩
      (step instructions[7]! (step instructions[6]! (step instructions[5]!
        (step instructions[4]! (step instructions[3]! (step instructions[2]!
          (step instructions[1]! (step instructions[0]! s)))))))) = _
    rw [show step instructions[0]! s = a from state_a,
      show step instructions[1]! a = b from state_b,
      show step instructions[2]! b = c from state_c,
      show step instructions[3]! c = d from state_d,
      show step instructions[4]! d = e from state_e,
      show step instructions[5]! e = f from state_f,
      show step instructions[6]! f = g from state_g,
      show step instructions[7]! g = h from state_h]
  dsimp only
  rw [unfoldSetup]
  refine ⟨e8.1.trans called, e8.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    rw [e8.2.1, e7.1, e6.2.1, e5.1, e4.2.1, e3.1, e2.2.1, e1.1, e0.1]
    simp only [Regs.set, descriptor, frame, privateStack, BitVec.sub_sub]
    first | done | (congr 1 <;> decide)
  rw [e8.2.2.1, returnPC, e7.2.1, e6.1, e5.2.1, e4.1, e3.2.1, e2.1, e1.2.1, e0.2.1,
    e7.1, e6.2.1, e5.1, e4.2.1, e3.1, e2.2.1, e1.1, e0.1]
  rw [e2.1, e1.1, e0.1, e1.2.1, e0.2.1]
  simp only [Regs.set, BitVec.add_zero]
  have pushed : frame s - 8#64 = privateStack s := by
    unfold frame privateStack
    rw [BitVec.sub_sub]
    rfl
  rw [pushed]
  change ((((s.mem.writeSize .q (frame s + 32#64) (s.mem.readSize .q s.regs.rsi)).writeSize
    .q (frame s + 40#64)
    ((s.mem.writeSize .q (frame s + 32#64) (s.mem.readSize .q s.regs.rsi)).readSize .q
      (s.regs.rdi + 1296#64))).writeSize .q (frame s + 48#64) 0x1b1fb1fb2#64).writeSize
    .q (privateStack s) (base + 49#64)) = _
  have second : frame s + 40#64 = descriptor s + 8#64 := by
    unfold descriptor
    rw [BitVec.add_assoc]
    rfl
  have third : frame s + 48#64 = descriptor s + 16#64 := by
    unfold descriptor
    rw [BitVec.add_assoc]
    rfl
  rw [second, third]
  exact congrArg (fun x => (((s.mem.writeSize .q (descriptor s) (s.mem.readSize .q s.regs.rsi)).writeSize
    .q (descriptor s + 8#64) x).writeSize .q (descriptor s + 16#64) 0x1b1fb1fb2#64).writeSize
    .q (privateStack s) (base + 49#64)) tableRead

end Libp2p.ConnHandle.X86_64
