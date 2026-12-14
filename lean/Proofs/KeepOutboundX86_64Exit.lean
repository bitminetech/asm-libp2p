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

theorem site60 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 230) r m [(base + 230,[(false,r.rsp,8)])]
      (base + 234) {r with rax := m.readSize .q (r.rsp)} m := by
  retire_site 60 with ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ using BitVec.and_self

theorem site61 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 234) r m [(base + 234,[(false,r.rsp + 8,8)])]
      (base + 239) {r with rcx := m.readSize .q (r.rsp + 8)} m := by
  retire_site 61 with ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ using BitVec.and_self

theorem site62 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 239) r m [(base + 239,[(false,r.rbx + r.rax * 4,4)])]
      (base + 242) {r with rdx := m.readSize .d (r.rbx + r.rax * 4) &&& 4294967295#64} m := by
  retire_site 62 with ⟨.mov .d (.reg .rdx) (.mem {base := some .rbx, index := some .rax, scale := .s4}), 3⟩ using BitVec.and_self

theorem site63 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 242) r m [(base + 242,[(false,r.rbx + r.rcx * 4,4)])]
      (base + 245) {r with rsi := m.readSize .d (r.rbx + r.rcx * 4) &&& 4294967295#64} m := by
  retire_site 63 with ⟨.mov .d (.reg .rsi) (.mem {base := some .rbx, index := some .rcx, scale := .s4}), 3⟩ using BitVec.and_self

theorem site64 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 245) r m [(base + 245,[(true,r.rbx + r.rcx * 4,4)])]
      (base + 248) r (m.writeSize .d (r.rbx + r.rcx * 4) (r.rdx &&& 4294967295#64)) := by
  retire_site 64 with ⟨.mov .d (.mem {base := some .rbx, index := some .rcx, scale := .s4}) (.reg .rdx), 3⟩ using BitVec.and_self

theorem site65 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 248) r m [(base + 248,[(true,r.rbx + r.rax * 4,4)])]
      (base + 251) r (m.writeSize .d (r.rbx + r.rax * 4) (r.rsi &&& 4294967295#64)) := by
  retire_site 65 with ⟨.mov .d (.mem {base := some .rbx, index := some .rax, scale := .s4}) (.reg .rsi), 3⟩ using BitVec.and_self

theorem site66 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 251) r m [(base + 251,[])]
      (base + 254) {r with r13 := r.r13 + 1} m := by
  retire_site 66 with ⟨.un .inc .q (.reg .r13), 3⟩ using BitVec.and_self

theorem site67 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 254) r m [(base + 254,[(false,r.rsp,8),(true,r.rsp,8)])]
      (base + 258) r (m.writeSize .q r.rsp (m.readSize .q r.rsp + 1)) := by
  retire_site 67 with ⟨.un .inc .q (.mem {base := some .rsp}), 4⟩ using BitVec.and_self

theorem site68 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 116#64) = true) :
    Block base (base + 258) r m [(base + 258,[])]
      (base + 116) r m := by
  retire_site 68 with ⟨.jmp (.rel (-147)), 5⟩ using target

theorem site69 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 263) r m [(base + 263,[])]
      (base + 265) {r with rax := 0} m := by
  retire_site 69 with ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ using BitVec.and_self

theorem site70 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 265) r m [(base + 265,[])]
      (base + 269) {r with rsp := r.rsp + 56} m := by
  retire_site 70 with ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ using BitVec.and_self

theorem site71 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 269) r m [(base + 269,[(false,r.rsp,8)])]
      (base + 271) {r with rsp := r.rsp + 8, r15 := m.readSize .q r.rsp} m := by
  retire_site 71 with ⟨.pop .q (.reg .r15), 2⟩ using BitVec.and_self

theorem site72 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 271) r m [(base + 271,[(false,r.rsp,8)])]
      (base + 273) {r with rsp := r.rsp + 8, r14 := m.readSize .q r.rsp} m := by
  retire_site 72 with ⟨.pop .q (.reg .r14), 2⟩ using BitVec.and_self

theorem site73 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 273) r m [(base + 273,[(false,r.rsp,8)])]
      (base + 275) {r with rsp := r.rsp + 8, r13 := m.readSize .q r.rsp} m := by
  retire_site 73 with ⟨.pop .q (.reg .r13), 2⟩ using BitVec.and_self

theorem site74 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 275) r m [(base + 275,[(false,r.rsp,8)])]
      (base + 277) {r with rsp := r.rsp + 8, r12 := m.readSize .q r.rsp} m := by
  retire_site 74 with ⟨.pop .q (.reg .r12), 2⟩ using BitVec.and_self

theorem site75 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 277) r m [(base + 277,[(false,r.rsp,8)])]
      (base + 278) {r with rsp := r.rsp + 8, rbp := m.readSize .q r.rsp} m := by
  retire_site 75 with ⟨.pop .q (.reg .rbp), 1⟩ using BitVec.and_self

theorem site76 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 278) r m [(base + 278,[(false,r.rsp,8)])]
      (base + 279) {r with rsp := r.rsp + 8, rbx := m.readSize .q r.rsp} m := by
  retire_site 76 with ⟨.pop .q (.reg .rbx), 1⟩ using BitVec.and_self

theorem site77 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (m.readSize .q r.rsp) = true) :
    Block base (base + 279) r m [(base + 279,[(false,r.rsp,8)])]
      (m.readSize .q r.rsp) {r with rsp := r.rsp + 8} m := by
  retire_site 77 with ⟨.ret, 1⟩ using target

end Libp2p.KeepOutbound.X86_64
