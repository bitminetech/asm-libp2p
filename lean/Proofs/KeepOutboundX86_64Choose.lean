import Proofs.KeepOutboundX86_64Blocks

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

set_option linter.unusedSimpArgs false

theorem site13 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 38) r m [(base + 38,[]),(base + 41,[])]
      (base + 45) {r with rbp := if r.r12.toNat ≤ r.rbp.toNat then r.r12 else r.rbp} m := by
  intro s h code
  obtain ⟨pc,live,rfl,rfl⟩ := h
  let op : Instr := ⟨.bin .cmp .q (.reg .rbp) (.reg .r12),3⟩
  let u := step op s
  have one := single ⟨13,by decide⟩ op rfl code live pc
  have effect : At (base + 41) s.regs s.mem u ∧ Kept s u ∧
      u.flags.cf = decide (s.regs.rbp.toNat < s.regs.r12.toNat) := by
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
    all_goals simp [u,op,step,Cpu.stopped,live,pc,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.readMem,Regs.get,Cpu.setFlags,Cpu.setRip,Flags.logic,
      Flags.fromResult,Flags.sub,Flags.subResult,Flags.subCF,Value.uval,Value.isZero,Value.trunc,
      Size.mask,maskWord,Ea.addr,Ea.offset,ambient,BitVec.add_assoc,Cpu.undefBit,BitVec.and_assoc]
  obtain ⟨⟨atJump,running,regs,mem⟩,kept,flag⟩ := effect
  have two := single ⟨14,by decide⟩ ⟨.cmov .ae .q .rbp (.reg .r12),4⟩ rfl (mem ▸ code) running atJump
  simp [op,observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
  simp [observe,atJump] at two
  refine ⟨_,one.append two,⟨?_,?_,?_,?_⟩,kept.trans ⟨?_,?_,?_⟩⟩
  all_goals simp [step,Cpu.stopped,Op.lockIllegal,running,atJump,Cc.eval,flag,
    Cpu.setRipChecked,Cpu.setRip,BitVec.add_assoc,regs,mem,ambient,
    Cpu.readOperand,Cpu.getReg,Regs.get,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,maskWord]
  all_goals split <;> simp_all only [ambient,regs,mem,running,true_and]

end Libp2p.KeepOutbound.X86_64
