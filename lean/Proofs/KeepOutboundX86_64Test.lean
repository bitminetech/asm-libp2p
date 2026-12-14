import Proofs.KeepOutboundX86_64Blocks

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

set_option linter.unusedSimpArgs false

theorem site44 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 254#64) = true) :
    Block base (base + 169) r m [(base + 169,[]),(base + 172,[])]
      (if r.rax = 0 then base + 254 else base + 174) r m := by
  intro s h code
  obtain ⟨pc,live,rfl,rfl⟩ := h
  let op : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
  let u := step op s
  have one := single ⟨44,by decide⟩ op rfl code live pc
  have effect : At (base + 172) s.regs s.mem u ∧ Kept s u ∧
      u.flags.zf = (s.regs.rax == 0) := by
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [u,op,step,Cpu.stopped,live,pc,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.readMem,Regs.get,Cpu.setFlags,Cpu.setRip,Flags.logic,
      Flags.fromResult,Flags.sub,Flags.subResult,Flags.subCF,Value.uval,Value.isZero,Value.trunc,
      Size.mask,maskWord,Ea.addr,Ea.offset,ambient,BitVec.add_assoc,Cpu.undefBit,BitVec.and_assoc]
  obtain ⟨⟨atJump,running,regs,mem⟩,kept,flag⟩ := effect
  have two := single ⟨45,by decide⟩ ⟨.jcc .e 80,2⟩ rfl (mem ▸ code) running atJump
  simp [op,observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
  simp [observe,atJump] at two
  refine ⟨_,one.append two,⟨?_,?_,?_,?_⟩,kept.trans ⟨?_,?_,?_⟩⟩
  all_goals simp [step,Cpu.stopped,Op.lockIllegal,running,atJump,Cc.eval,flag,
    Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,target,regs,mem,ambient,
    Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,maskWord]
  all_goals split <;> simp_all only [ambient,regs,mem,running,true_and]

theorem site47 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 263#64) = true) :
    Block base (base + 179) r m [(base + 179,[]),(base + 182,[])]
      (if r.rsi = 0 then base + 263 else base + 184) r m := by
  intro s h code
  obtain ⟨pc,live,rfl,rfl⟩ := h
  let op : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi),3⟩
  let u := step op s
  have one := single ⟨47,by decide⟩ op rfl code live pc
  have effect : At (base + 182) s.regs s.mem u ∧ Kept s u ∧
      u.flags.zf = (s.regs.rsi == 0) := by
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [u,op,step,Cpu.stopped,live,pc,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.readMem,Regs.get,Cpu.setFlags,Cpu.setRip,Flags.logic,
      Flags.fromResult,Flags.sub,Flags.subResult,Flags.subCF,Value.uval,Value.isZero,Value.trunc,
      Size.mask,maskWord,Ea.addr,Ea.offset,ambient,BitVec.add_assoc,Cpu.undefBit,BitVec.and_assoc]
  obtain ⟨⟨atJump,running,regs,mem⟩,kept,flag⟩ := effect
  have two := single ⟨48,by decide⟩ ⟨.jcc .e 79,2⟩ rfl (mem ▸ code) running atJump
  simp [op,observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
  simp [observe,atJump] at two
  refine ⟨_,one.append two,⟨?_,?_,?_,?_⟩,kept.trans ⟨?_,?_,?_⟩⟩
  all_goals simp [step,Cpu.stopped,Op.lockIllegal,running,atJump,Cc.eval,flag,
    Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,target,regs,mem,ambient,
    Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,maskWord]
  all_goals split <;> simp_all only [ambient,regs,mem,running,true_and]

theorem site58 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 174#64) = true) :
    Block base (base + 225) r m [(base + 225,[]),(base + 228,[])]
      (if r.rax = 0 then base + 230 else base + 174) r m := by
  intro s h code
  obtain ⟨pc,live,rfl,rfl⟩ := h
  let op : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
  let u := step op s
  have one := single ⟨58,by decide⟩ op rfl code live pc
  have effect : At (base + 228) s.regs s.mem u ∧ Kept s u ∧
      u.flags.zf = (s.regs.rax == 0) := by
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [u,op,step,Cpu.stopped,live,pc,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.readMem,Regs.get,Cpu.setFlags,Cpu.setRip,Flags.logic,
      Flags.fromResult,Flags.sub,Flags.subResult,Flags.subCF,Value.uval,Value.isZero,Value.trunc,
      Size.mask,maskWord,Ea.addr,Ea.offset,ambient,BitVec.add_assoc,Cpu.undefBit,BitVec.and_assoc]
  obtain ⟨⟨atJump,running,regs,mem⟩,kept,flag⟩ := effect
  have two := single ⟨59,by decide⟩ ⟨.jcc .ne (-56),2⟩ rfl (mem ▸ code) running atJump
  simp [op,observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
  simp [observe,atJump] at two
  refine ⟨_,one.append two,⟨?_,?_,?_,?_⟩,kept.trans ⟨?_,?_,?_⟩⟩
  all_goals simp [step,Cpu.stopped,Op.lockIllegal,running,atJump,Cc.eval,flag,
    Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,target,regs,mem,ambient,
    Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,maskWord]
  all_goals split <;> simp_all only [ambient,regs,mem,running,true_and]

end Libp2p.KeepOutbound.X86_64
