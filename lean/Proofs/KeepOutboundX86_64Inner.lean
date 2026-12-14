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

theorem site20 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 65) r m [(base + 65,[(true,r.rsp + 32,8)])]
      (base + 70) r (m.writeSize .q (r.rsp + 32) r.rsi) := by
  retire_site 20 with ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ using BitVec.and_self

theorem site21 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 70) r m [(base + 70,[])]
      (base + 73) {r with rdi := r.rbx} m := by
  retire_site 21 with ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ using BitVec.and_self

theorem site22 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 73) r m [(base + 73,[])]
      (base + 78) {r with rsi := r.rsp + 32} m := by
  retire_site 22 with ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ using BitVec.and_self

theorem site23 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 78) r m [(base + 78,[(false,r.rsp + 24,8)])]
      (base + 83) {r with rdx := m.readSize .q (r.rsp + 24)} m := by
  retire_site 23 with ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ using BitVec.and_self

theorem site24 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 83) r m [(base + 83,[])]
      (base + 88) {r with rcx := r.rsp + 40} m := by
  retire_site 24 with ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ using BitVec.and_self

theorem site26 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 93) r m [(base + 93,[(false,r.rsp + 40,8)])]
      (base + 98) {r with rax := m.readSize .q (r.rsp + 40)} m := by
  retire_site 26 with ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ using BitVec.and_self

theorem site27 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 98) r m [(base + 98,[])]
      (base + 101) {r with r13 := r.r13 + r.rax} m := by
  retire_site 27 with ⟨.bin .add .q (.reg .r13) (.reg .rax), 3⟩ using BitVec.and_self

theorem site28 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 101) r m [(base + 101,[(false,r.rsp,8),(true,r.rsp,8)])]
      (base + 105) r (m.writeSize .q r.rsp (m.readSize .q r.rsp + 1)) := by
  retire_site 28 with ⟨.un .inc .q (.mem {base := some .rsp}), 4⟩ using BitVec.and_self

theorem site29 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 56#64) = true) :
    Block base (base + 105) r m [(base + 105,[])]
      (base + 56) r m := by
  retire_site 29 with ⟨.jmp (.rel (-51)), 2⟩ using target

theorem site30 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 107) r m [(base + 107,[(true,r.rsp,8)])]
      (base + 111) r (m.writeSize .q (r.rsp) r.rbp) := by
  retire_site 30 with ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbp), 4⟩ using BitVec.and_self

theorem site31 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 111) r m [(base + 111,[(true,r.rsp + 8,8)])]
      (base + 116) r (m.writeSize .q (r.rsp + 8) r.rbp) := by
  retire_site 31 with ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rbp), 5⟩ using BitVec.and_self

theorem site34 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 127) r m [(base + 127,[(false,r.rsp,8)])]
      (base + 131) {r with rsi := m.readSize .q (r.rsp)} m := by
  retire_site 34 with ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩ using BitVec.and_self

theorem site37 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 136) r m [(base + 136,[(true,r.rsp + 32,8)])]
      (base + 141) r (m.writeSize .q (r.rsp + 32) r.rsi) := by
  retire_site 37 with ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ using BitVec.and_self

theorem site38 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 141) r m [(base + 141,[])]
      (base + 144) {r with rdi := r.rbx} m := by
  retire_site 38 with ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ using BitVec.and_self

theorem site39 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 144) r m [(base + 144,[])]
      (base + 149) {r with rsi := r.rsp + 32} m := by
  retire_site 39 with ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ using BitVec.and_self

theorem site40 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 149) r m [(base + 149,[(false,r.rsp + 24,8)])]
      (base + 154) {r with rdx := m.readSize .q (r.rsp + 24)} m := by
  retire_site 40 with ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ using BitVec.and_self

theorem site41 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 154) r m [(base + 154,[])]
      (base + 159) {r with rcx := r.rsp + 40} m := by
  retire_site 41 with ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ using BitVec.and_self

theorem site43 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 164) r m [(base + 164,[(false,r.rsp + 40,8)])]
      (base + 169) {r with rax := m.readSize .q (r.rsp + 40)} m := by
  retire_site 43 with ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ using BitVec.and_self

theorem site46 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 174) r m [(base + 174,[(false,r.rsp + 8,8)])]
      (base + 179) {r with rsi := m.readSize .q (r.rsp + 8)} m := by
  retire_site 46 with ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ using BitVec.and_self

theorem site49 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 184) r m [(base + 184,[])]
      (base + 187) {r with rsi := r.rsi - 1} m := by
  retire_site 49 with ⟨.un .dec .q (.reg .rsi), 3⟩ using BitVec.and_self

theorem site50 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 187) r m [(base + 187,[(true,r.rsp + 8,8)])]
      (base + 192) r (m.writeSize .q (r.rsp + 8) r.rsi) := by
  retire_site 50 with ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ using BitVec.and_self

theorem site51 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 192) r m [(base + 192,[(true,r.rsp + 32,8)])]
      (base + 197) r (m.writeSize .q (r.rsp + 32) r.rsi) := by
  retire_site 51 with ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ using BitVec.and_self

theorem site52 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 197) r m [(base + 197,[])]
      (base + 200) {r with rdi := r.rbx} m := by
  retire_site 52 with ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ using BitVec.and_self

theorem site53 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 200) r m [(base + 200,[])]
      (base + 205) {r with rsi := r.rsp + 32} m := by
  retire_site 53 with ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ using BitVec.and_self

theorem site54 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 205) r m [(base + 205,[(false,r.rsp + 24,8)])]
      (base + 210) {r with rdx := m.readSize .q (r.rsp + 24)} m := by
  retire_site 54 with ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ using BitVec.and_self

theorem site55 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 210) r m [(base + 210,[])]
      (base + 215) {r with rcx := r.rsp + 40} m := by
  retire_site 55 with ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ using BitVec.and_self

theorem site57 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 220) r m [(base + 220,[(false,r.rsp + 40,8)])]
      (base + 225) {r with rax := m.readSize .q (r.rsp + 40)} m := by
  retire_site 57 with ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ using BitVec.and_self

end Libp2p.KeepOutbound.X86_64
