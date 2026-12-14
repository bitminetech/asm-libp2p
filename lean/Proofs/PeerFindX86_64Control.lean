import Proofs.PeerFindX86_64Blocks

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false

def occupiedWord (r : Regs) (m : Mem) : Val := m.readSize .d (r.r12 + 4) &&& 4294967295#64

theorem site14 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 182#64) = true) :
    Block base (base + 43) r m [pcEvent (base + 43) 3, pcEvent (base + 46) 6]
      (if r.r13 = 0 then base + 182 else base + 52) r m := by
  intro s h code
  obtain ⟨pc, live, rfl, rfl⟩ := h
  let op : Instr := ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩
  let u := step op s
  have one := single ⟨14, by decide⟩ op rfl code live pc
  have effect : At (base + 46) s.regs s.mem u ∧ ambient u = ambient s ∧
      u.flags.zf = (s.regs.r13 == 0) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp [u, op, step, Cpu.stopped, live, pc, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic,
      Flags.fromResult, Flags.sub, Flags.subResult, Value.isZero, Value.trunc, Size.mask, maskWord,
      Ea.addr, Ea.offset, ambient, occupiedWord, BitVec.add_assoc, Cpu.undefBit, BitVec.and_assoc]
  obtain ⟨⟨atJump, running, regs, mem⟩, kept, flag⟩ := effect
  have two := single ⟨15, by decide⟩ ⟨.jcc .e 130, 6⟩ rfl (mem ▸ code) running atJump
  simp [op, observe, VarintPut.X86_64.observe, pc, Ea.addr, Ea.offset, Regs.get] at one
  simp [observe, VarintPut.X86_64.observe, atJump] at two
  refine ⟨_, one.append two, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, atJump, Cc.eval, flag,
    Cpu.setRipChecked, Cpu.setRip, BitVec.add_assoc, target, regs, mem]
  all_goals split <;> simp_all only [ambient, regs, mem, kept, running]

theorem site16 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 167#64) = true) :
    Block base (base + 52) r m [readEvent (base + 52) 6 (r.r12 + 4) 4, pcEvent (base + 58) 2]
      (if occupiedWord r m = 0 then base + 167 else base + 60) r m := by
  intro s h code
  obtain ⟨pc, live, rfl, rfl⟩ := h
  let op : Instr := ⟨.bin .cmp .d (.mem {base := some .r12, disp := 4}) (.imm 0), 6⟩
  let u := step op s
  have one := single ⟨16, by decide⟩ op rfl code live pc
  have effect : At (base + 58) s.regs s.mem u ∧ ambient u = ambient s ∧
      u.flags.zf = (occupiedWord s.regs s.mem == 0) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp [u, op, step, Cpu.stopped, live, pc, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic,
      Flags.fromResult, Flags.sub, Flags.subResult, Value.isZero, Value.trunc, Size.mask, maskWord,
      Ea.addr, Ea.offset, ambient, occupiedWord, BitVec.add_assoc, Cpu.undefBit, BitVec.and_assoc]
  obtain ⟨⟨atJump, running, regs, mem⟩, kept, flag⟩ := effect
  have two := single ⟨17, by decide⟩ ⟨.jcc .e 107, 2⟩ rfl (mem ▸ code) running atJump
  simp [op, observe, VarintPut.X86_64.observe, pc, Ea.addr, Ea.offset, Regs.get] at one
  simp [observe, VarintPut.X86_64.observe, atJump] at two
  refine ⟨_, one.append two, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, atJump, Cc.eval, flag,
    Cpu.setRipChecked, Cpu.setRip, BitVec.add_assoc, target, regs, mem]
  all_goals split <;> simp_all only [ambient, regs, mem, kept, running]

theorem site34 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 167#64) = true) :
    Block base (base + 154) r m [pcEvent (base + 154) 3, pcEvent (base + 157) 2]
      (if r.rax = 0 then base + 167 else base + 159) r m := by
  intro s h code
  obtain ⟨pc, live, rfl, rfl⟩ := h
  let op : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  let u := step op s
  have one := single ⟨34, by decide⟩ op rfl code live pc
  have effect : At (base + 157) s.regs s.mem u ∧ ambient u = ambient s ∧
      u.flags.zf = (s.regs.rax == 0) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp [u, op, step, Cpu.stopped, live, pc, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.logic,
      Flags.fromResult, Flags.sub, Flags.subResult, Value.isZero, Value.trunc, Size.mask, maskWord,
      Ea.addr, Ea.offset, ambient, occupiedWord, BitVec.add_assoc, Cpu.undefBit, BitVec.and_assoc]
  obtain ⟨⟨atJump, running, regs, mem⟩, kept, flag⟩ := effect
  have two := single ⟨35, by decide⟩ ⟨.jcc .e 8, 2⟩ rfl (mem ▸ code) running atJump
  simp [op, observe, VarintPut.X86_64.observe, pc, Ea.addr, Ea.offset, Regs.get] at one
  simp [observe, VarintPut.X86_64.observe, atJump] at two
  refine ⟨_, one.append two, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, atJump, Cc.eval, flag,
    Cpu.setRipChecked, Cpu.setRip, BitVec.add_assoc, target, regs, mem]
  all_goals split <;> simp_all only [ambient, regs, mem, kept, running]

end Libp2p.PeerFind.X86_64
