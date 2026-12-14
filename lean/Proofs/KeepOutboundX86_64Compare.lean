import Proofs.KeepOutboundX86_64Blocks

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

set_option linter.unusedSimpArgs false

theorem site18 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 107#64) = true) :
    Block base (base + 60) r m [(base + 60,[]),(base + 63,[])]
      (if r.rbp.toNat ≤ r.rsi.toNat then base + 107 else base + 65) r m := by
  intro s h code
  obtain ⟨pc,live,rfl,rfl⟩ := h
  let op : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .rbp),3⟩
  let u := step op s
  have one := single ⟨18,by decide⟩ op rfl code live pc
  have effect : At (base + 63) s.regs s.mem u ∧ Kept s u ∧
      u.flags.cf = decide (s.regs.rsi.toNat < s.regs.rbp.toNat) := by
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [u,op,step,Cpu.stopped,live,pc,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.readMem,Regs.get,Cpu.setFlags,Cpu.setRip,Flags.logic,
      Flags.fromResult,Flags.sub,Flags.subResult,Flags.subCF,Value.uval,Value.isZero,Value.trunc,
      Size.mask,maskWord,Ea.addr,Ea.offset,ambient,BitVec.add_assoc,Cpu.undefBit,BitVec.and_assoc]
  obtain ⟨⟨atJump,running,regs,mem⟩,kept,flag⟩ := effect
  have two := single ⟨19,by decide⟩ ⟨.jcc .ae 42,2⟩ rfl (mem ▸ code) running atJump
  simp [op,observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
  simp [observe,atJump] at two
  refine ⟨_,one.append two,⟨?_,?_,?_,?_⟩,kept.trans ⟨?_,?_,?_⟩⟩
  all_goals simp [step,Cpu.stopped,Op.lockIllegal,running,atJump,Cc.eval,flag,
    Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,target,regs,mem,ambient,
    Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,maskWord]
  all_goals split <;> simp_all only [ambient,regs,mem,running,true_and]

theorem site32 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 263#64) = true) :
    Block base (base + 116) r m [(base + 116,[(false,r.rsp + 16,8)]),(base + 121,[])]
      (if (m.readSize .q (r.rsp + 16)).toNat ≤ r.r13.toNat then base + 263 else base + 127) r m := by
  intro s h code
  obtain ⟨pc,live,rfl,rfl⟩ := h
  let op : Instr := ⟨.bin .cmp .q (.reg .r13) (.mem {base := some .rsp, disp := 16}),5⟩
  let u := step op s
  have one := single ⟨32,by decide⟩ op rfl code live pc
  have effect : At (base + 121) s.regs s.mem u ∧ Kept s u ∧
      u.flags.cf = decide (s.regs.r13.toNat < (s.mem.readSize .q (s.regs.rsp + 16)).toNat) := by
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [u,op,step,Cpu.stopped,live,pc,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.readMem,Regs.get,Cpu.setFlags,Cpu.setRip,Flags.logic,
      Flags.fromResult,Flags.sub,Flags.subResult,Flags.subCF,Value.uval,Value.isZero,Value.trunc,
      Size.mask,maskWord,Ea.addr,Ea.offset,ambient,BitVec.add_assoc,Cpu.undefBit,BitVec.and_assoc]
  obtain ⟨⟨atJump,running,regs,mem⟩,kept,flag⟩ := effect
  have two := single ⟨33,by decide⟩ ⟨.jcc .ae 136,6⟩ rfl (mem ▸ code) running atJump
  simp [op,observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
  simp [observe,atJump] at two
  refine ⟨_,one.append two,⟨?_,?_,?_,?_⟩,kept.trans ⟨?_,?_,?_⟩⟩
  all_goals simp [step,Cpu.stopped,Op.lockIllegal,running,atJump,Cc.eval,flag,
    Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,target,regs,mem,ambient,
    Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,maskWord]
  all_goals split <;> simp_all only [ambient,regs,mem,running,true_and]

theorem site35 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 263#64) = true) :
    Block base (base + 131) r m [(base + 131,[]),(base + 134,[])]
      (if r.r12.toNat ≤ r.rsi.toNat then base + 263 else base + 136) r m := by
  intro s h code
  obtain ⟨pc,live,rfl,rfl⟩ := h
  let op : Instr := ⟨.bin .cmp .q (.reg .rsi) (.reg .r12),3⟩
  let u := step op s
  have one := single ⟨35,by decide⟩ op rfl code live pc
  have effect : At (base + 134) s.regs s.mem u ∧ Kept s u ∧
      u.flags.cf = decide (s.regs.rsi.toNat < s.regs.r12.toNat) := by
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [u,op,step,Cpu.stopped,live,pc,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.readMem,Regs.get,Cpu.setFlags,Cpu.setRip,Flags.logic,
      Flags.fromResult,Flags.sub,Flags.subResult,Flags.subCF,Value.uval,Value.isZero,Value.trunc,
      Size.mask,maskWord,Ea.addr,Ea.offset,ambient,BitVec.add_assoc,Cpu.undefBit,BitVec.and_assoc]
  obtain ⟨⟨atJump,running,regs,mem⟩,kept,flag⟩ := effect
  have two := single ⟨36,by decide⟩ ⟨.jcc .ae 127,2⟩ rfl (mem ▸ code) running atJump
  simp [op,observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
  simp [observe,atJump] at two
  refine ⟨_,one.append two,⟨?_,?_,?_,?_⟩,kept.trans ⟨?_,?_,?_⟩⟩
  all_goals simp [step,Cpu.stopped,Op.lockIllegal,running,atJump,Cc.eval,flag,
    Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,target,regs,mem,ambient,
    Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,maskWord]
  all_goals split <;> simp_all only [ambient,regs,mem,running,true_and]

end Libp2p.KeepOutbound.X86_64
