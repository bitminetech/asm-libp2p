import Proofs.KeepOutboundX86_64Blocks

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

set_option linter.unusedSimpArgs false

local macro "retire_site " i:num " with " op:term " using " cond:ident : tactic =>
  `(tactic|
    (intro s h code
     obtain ⟨pc, live, regs, mem⟩ := h
     subst_vars
     have one := single ⟨$i, by decide⟩ $op rfl code live pc
     simp [observe,YamuxHeader.X86_64.operandAccess,pc,Ea.addr,Ea.offset,Regs.get,Size.bytes] at one
     refine ⟨_,one,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
     all_goals simp [step,Cpu.stopped,Op.lockIllegal,live,pc,wellFormed2,Operand.isMem,
       Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
       Cpu.setRipChecked,Cpu.push,Cpu.popValue,Cpu.halt,Cpu.undefBit,Cpu.writeMem,Regs.get,Regs.set,
       Ea.addr,Ea.offset,Value.trunc,Size.mask,Value.writeView,maskWord,BitVec.add_assoc,
       Flags.subResult,Flags.addResult,Flags.sub,Flags.add,Flags.logic,Flags.fromResult,Flags.inc,Flags.dec,Scale.toVal,
       VarintLength.X86_64.ambient,$cond:term]))

theorem site0 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 0) r m [(base,[(true,r.rsp - 8,8)])]
      (base + 1) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.rbx) := by
  retire_site 0 with ⟨.push .q (.reg .rbx), 1⟩ using BitVec.and_self

theorem site1 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 1) r m [(base + 1,[(true,r.rsp - 8,8)])]
      (base + 2) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.rbp) := by
  retire_site 1 with ⟨.push .q (.reg .rbp), 1⟩ using BitVec.and_self

theorem site2 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 2) r m [(base + 2,[(true,r.rsp - 8,8)])]
      (base + 4) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r12) := by
  retire_site 2 with ⟨.push .q (.reg .r12), 2⟩ using BitVec.and_self

theorem site3 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 4) r m [(base + 4,[(true,r.rsp - 8,8)])]
      (base + 6) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r13) := by
  retire_site 3 with ⟨.push .q (.reg .r13), 2⟩ using BitVec.and_self

theorem site4 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 6) r m [(base + 6,[(true,r.rsp - 8,8)])]
      (base + 8) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r14) := by
  retire_site 4 with ⟨.push .q (.reg .r14), 2⟩ using BitVec.and_self

theorem site5 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 8) r m [(base + 8,[(true,r.rsp - 8,8)])]
      (base + 10) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r15) := by
  retire_site 5 with ⟨.push .q (.reg .r15), 2⟩ using BitVec.and_self

theorem site6 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 10) r m [(base + 10,[])]
      (base + 14) {r with rsp := r.rsp - 56} m := by
  retire_site 6 with ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ using BitVec.and_self

theorem site7 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 14) r m [(base + 14,[])]
      (base + 17) {r with rbx := r.rdi} m := by
  retire_site 7 with ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ using BitVec.and_self

theorem site8 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 17) r m [(base + 17,[(true,r.rsp + 24,8)])]
      (base + 22) r (m.writeSize .q (r.rsp + 24) r.rdx) := by
  retire_site 8 with ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ using BitVec.and_self

theorem site9 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 22) r m [(base + 22,[(false,r.rsi,8)])]
      (base + 25) {r with rbp := m.readSize .q (r.rsi)} m := by
  retire_site 9 with ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ using BitVec.and_self

theorem site10 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 25) r m [(base + 25,[(false,r.rsi + 8,8)])]
      (base + 29) {r with r12 := m.readSize .q (r.rsi + 8)} m := by
  retire_site 10 with ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩ using BitVec.and_self

theorem site11 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 29) r m [(base + 29,[(false,r.rsi + 16,8)])]
      (base + 33) {r with rax := m.readSize .q (r.rsi + 16)} m := by
  retire_site 11 with ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩ using BitVec.and_self

theorem site12 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 33) r m [(base + 33,[(true,r.rsp + 16,8)])]
      (base + 38) r (m.writeSize .q (r.rsp + 16) r.rax) := by
  retire_site 12 with ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ using BitVec.and_self

theorem site15 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 45) r m [(base + 45,[])]
      (base + 48) {r with r13 := 0} m := by
  retire_site 15 with ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ using BitVec.and_self

theorem site16 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 48) r m [(base + 48,[(true,r.rsp,8)])]
      (base + 56) r (m.writeSize .q (r.rsp) 0) := by
  retire_site 16 with ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩ using BitVec.and_self

theorem site17 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 56) r m [(base + 56,[(false,r.rsp,8)])]
      (base + 60) {r with rsi := m.readSize .q (r.rsp)} m := by
  retire_site 17 with ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩ using BitVec.and_self

end Libp2p.KeepOutbound.X86_64
