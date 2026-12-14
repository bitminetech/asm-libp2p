import Proofs.PeerFindX86_64Blocks

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

local macro "retire_site " i:num " with " op:term " using " cond:ident : tactic =>
  `(tactic|
    (intro s h code
     obtain ⟨pc, live, regs, mem⟩ := h
     subst_vars
     have one := single ⟨$i, by decide⟩ $op rfl code live pc
     simp [observe, VarintPut.X86_64.observe, pc, Ea.addr, Ea.offset, Regs.get] at one
     refine ⟨_, one, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
     all_goals simp [step, Cpu.stopped, Op.lockIllegal, live, pc, wellFormed2, Operand.isMem,
       Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
       Cpu.setRipChecked, Cpu.push, Cpu.popValue, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Regs.set,
       Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView, maskWord, BitVec.add_assoc,
       Flags.subResult, Flags.addResult, VarintLength.X86_64.ambient, $cond:term]))

theorem site0 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 0) r m [writeEvent base 1 (r.rsp - 8)]
      (base + 1) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.rbx) := by
  retire_site 0 with ⟨.push .q (.reg .rbx), 1⟩ using BitVec.and_self

theorem site1 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 1) r m [writeEvent (base + 1) 1 (r.rsp - 8)]
      (base + 2) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.rbp) := by
  retire_site 1 with ⟨.push .q (.reg .rbp), 1⟩ using BitVec.and_self

theorem site2 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 2) r m [writeEvent (base + 2) 2 (r.rsp - 8)]
      (base + 4) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r12) := by
  retire_site 2 with ⟨.push .q (.reg .r12), 2⟩ using BitVec.and_self

theorem site3 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 4) r m [writeEvent (base + 4) 2 (r.rsp - 8)]
      (base + 6) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r13) := by
  retire_site 3 with ⟨.push .q (.reg .r13), 2⟩ using BitVec.and_self

theorem site4 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 6) r m [writeEvent (base + 6) 2 (r.rsp - 8)]
      (base + 8) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r14) := by
  retire_site 4 with ⟨.push .q (.reg .r14), 2⟩ using BitVec.and_self

theorem site5 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 8) r m [writeEvent (base + 8) 2 (r.rsp - 8)]
      (base + 10) {r with rsp := r.rsp - 8} (m.writeSize .q (r.rsp - 8) r.r15) := by
  retire_site 5 with ⟨.push .q (.reg .r15), 2⟩ using BitVec.and_self

theorem site6 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 10) r m [pcEvent (base + 10) 4]
      (base + 14) {r with rsp := r.rsp - 104} m := by
  retire_site 6 with ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ using BitVec.and_self

theorem site7 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 14) r m [pcEvent (base + 14) 3]
      (base + 17) {r with r15 := r.rdi} m := by
  retire_site 7 with ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ using BitVec.and_self

theorem site8 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 17) r m [pcEvent (base + 17) 3]
      (base + 20) {r with rbx := r.rsi} m := by
  retire_site 8 with ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ using BitVec.and_self

theorem site9 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 20) r m [readEvent (base + 20) 3 r.rdx]
      (base + 23) {r with rbp := m.readSize .q r.rdx} m := by
  retire_site 9 with ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx}), 3⟩ using BitVec.and_self

theorem site10 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 23) r m [pcEvent (base + 23) 3]
      (base + 26) {r with r14 := r.rcx} m := by
  retire_site 10 with ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩ using BitVec.and_self

theorem site11 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 26) r m [readEvent (base + 26) 7 (r.r15 + 1328)]
      (base + 33) {r with r12 := m.readSize .q (r.r15 + 1328)} m := by
  retire_site 11 with ⟨.mov .q (.reg .r12) (.mem {base := some .r15, disp := 1328}), 7⟩ using BitVec.and_self

theorem site12 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 33) r m [pcEvent (base + 33) 3]
      (base + 36) {r with r12 := r.r12 + r.r15} m := by
  retire_site 12 with ⟨.bin .add .q (.reg .r12) (.reg .r15), 3⟩ using BitVec.and_self

theorem site13 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 36) r m [readEvent (base + 36) 7 (r.r15 + 1336)]
      (base + 43) {r with r13 := m.readSize .q (r.r15 + 1336)} m := by
  retire_site 13 with ⟨.mov .q (.reg .r13) (.mem {base := some .r15, disp := 1336}), 7⟩ using BitVec.and_self

theorem site18 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 60) r m [pcEvent (base + 60) 5]
      (base + 65) {r with rdi := (r.r12 + 24)} m := by
  retire_site 18 with ⟨.lea .q .rdi {base := some .r12, disp := 24}, 5⟩ using BitVec.and_self

theorem site19 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 65) r m [readEvent (base + 65) 5 (r.r12 + 16)]
      (base + 70) {r with rsi := m.readSize .q (r.r12 + 16)} m := by
  retire_site 19 with ⟨.mov .q (.reg .rsi) (.mem {base := some .r12, disp := 16}), 5⟩ using BitVec.and_self

theorem site20 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 70) r m [pcEvent (base + 70) 3]
      (base + 73) {r with rdx := r.rbx} m := by
  retire_site 20 with ⟨.mov .q (.reg .rdx) (.reg .rbx), 3⟩ using BitVec.and_self

theorem site21 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 73) r m [pcEvent (base + 73) 3]
      (base + 76) {r with rcx := r.rbp} m := by
  retire_site 21 with ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ using BitVec.and_self

theorem site22 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 76) r m [writeEvent (base + 76) 9 (r.rsp + 48)]
      (base + 85) r (m.writeSize .q (r.rsp + 48) 48) := by
  retire_site 22 with ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 48), 9⟩ using BitVec.and_self

theorem site23 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 85) r m [writeEvent (base + 85) 9 (r.rsp + 32)]
      (base + 94) r (m.writeSize .q (r.rsp + 32) 48) := by
  retire_site 23 with ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 48), 9⟩ using BitVec.and_self

theorem site24 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 94) r m [writeEvent (base + 94) 9 (r.rsp + 40)]
      (base + 103) r (m.writeSize .q (r.rsp + 40) 0) := by
  retire_site 24 with ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩ using BitVec.and_self

theorem site25 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 103) r m [writeEvent (base + 103) 9 (r.rsp + 56)]
      (base + 112) r (m.writeSize .q (r.rsp + 56) 0) := by
  retire_site 25 with ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩ using BitVec.and_self

theorem site26 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 112) r m [writeEvent (base + 112) 5 (r.rsp + 64)]
      (base + 117) r (m.writeSize .q (r.rsp + 64) r.rsi) := by
  retire_site 26 with ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩ using BitVec.and_self

theorem site27 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 117) r m [writeEvent (base + 117) 5 (r.rsp + 72)]
      (base + 122) r (m.writeSize .q (r.rsp + 72) r.rcx) := by
  retire_site 27 with ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩ using BitVec.and_self

theorem site28 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 122) r m [writeEvent (base + 122) 9 (r.rsp + 80)]
      (base + 131) r (m.writeSize .q (r.rsp + 80) 0) := by
  retire_site 28 with ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩ using BitVec.and_self

theorem site29 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 131) r m [pcEvent (base + 131) 3]
      (base + 134) {r with rsi := r.rdi} m := by
  retire_site 29 with ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩ using BitVec.and_self

theorem site30 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 134) r m [pcEvent (base + 134) 5]
      (base + 139) {r with rdi := (r.rsp + 32)} m := by
  retire_site 30 with ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ using BitVec.and_self

theorem site31 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 139) r m [pcEvent (base + 139) 5]
      (base + 144) {r with rcx := (r.rsp + 80)} m := by
  retire_site 31 with ⟨.lea .q .rcx {base := some .rsp, disp := 80}, 5⟩ using BitVec.and_self

theorem site33 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 149) r m [readEvent (base + 149) 5 (r.rsp + 80)]
      (base + 154) {r with rax := m.readSize .q (r.rsp + 80)} m := by
  retire_site 33 with ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩ using BitVec.and_self

theorem site36 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 159) r m [pcEvent (base + 159) 3]
      (base + 162) {r with rax := r.r12} m := by
  retire_site 36 with ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ using BitVec.and_self

theorem site37 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 162) r m [pcEvent (base + 162) 3]
      (base + 165) {r with rax := r.rax - r.r15} m := by
  retire_site 37 with ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ using BitVec.and_self

theorem site38 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 184#64) = true) :
    Block base (base + 165) r m [pcEvent (base + 165) 2]
      (base + 184) r m := by
  retire_site 38 with ⟨.jmp (.rel 17), 2⟩ using target

theorem site39 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 167) r m [pcEvent (base + 167) 7]
      (base + 174) {r with r12 := r.r12 + 184} m := by
  retire_site 39 with ⟨.bin .add .q (.reg .r12) (.imm 184), 7⟩ using BitVec.and_self

theorem site40 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 174) r m [pcEvent (base + 174) 3]
      (base + 177) {r with r13 := r.r13 - 1} m := by
  retire_site 40 with ⟨.un .dec .q (.reg .r13), 3⟩ using BitVec.and_self

theorem site41 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (base + 43#64) = true) :
    Block base (base + 177) r m [pcEvent (base + 177) 5]
      (base + 43) r m := by
  retire_site 41 with ⟨.jmp (.rel (-139)), 5⟩ using target

theorem site42 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 182) r m [pcEvent (base + 182) 2]
      (base + 184) {r with rax := 0} m := by
  retire_site 42 with ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ using BitVec.and_self

theorem site43 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 184) r m [writeEvent (base + 184) 3 r.r14]
      (base + 187) r (m.writeSize .q r.r14 r.rax) := by
  retire_site 43 with ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩ using BitVec.and_self

theorem site44 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 187) r m [pcEvent (base + 187) 2]
      (base + 189) {r with rax := 0} m := by
  retire_site 44 with ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ using BitVec.and_self

theorem site45 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 189) r m [pcEvent (base + 189) 4]
      (base + 193) {r with rsp := r.rsp + 104} m := by
  retire_site 45 with ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ using BitVec.and_self

theorem site46 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 193) r m [readEvent (base + 193) 2 r.rsp]
      (base + 195) {r with rsp := r.rsp + 8, r15 := m.readSize .q r.rsp} m := by
  retire_site 46 with ⟨.pop .q (.reg .r15), 2⟩ using BitVec.and_self

theorem site47 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 195) r m [readEvent (base + 195) 2 r.rsp]
      (base + 197) {r with rsp := r.rsp + 8, r14 := m.readSize .q r.rsp} m := by
  retire_site 47 with ⟨.pop .q (.reg .r14), 2⟩ using BitVec.and_self

theorem site48 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 197) r m [readEvent (base + 197) 2 r.rsp]
      (base + 199) {r with rsp := r.rsp + 8, r13 := m.readSize .q r.rsp} m := by
  retire_site 48 with ⟨.pop .q (.reg .r13), 2⟩ using BitVec.and_self

theorem site49 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 199) r m [readEvent (base + 199) 2 r.rsp]
      (base + 201) {r with rsp := r.rsp + 8, r12 := m.readSize .q r.rsp} m := by
  retire_site 49 with ⟨.pop .q (.reg .r12), 2⟩ using BitVec.and_self

theorem site50 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 201) r m [readEvent (base + 201) 1 r.rsp]
      (base + 202) {r with rsp := r.rsp + 8, rbp := m.readSize .q r.rsp} m := by
  retire_site 50 with ⟨.pop .q (.reg .rbp), 1⟩ using BitVec.and_self

theorem site51 (base : Val) (r : Regs) (m : Mem) :
    Block base (base + 202) r m [readEvent (base + 202) 1 r.rsp]
      (base + 203) {r with rsp := r.rsp + 8, rbx := m.readSize .q r.rsp} m := by
  retire_site 51 with ⟨.pop .q (.reg .rbx), 1⟩ using BitVec.and_self

theorem site52 (base : Val) (r : Regs) (m : Mem)
    (target : canonical (m.readSize .q r.rsp) = true) :
    Block base (base + 203) r m [readEvent (base + 203) 1 r.rsp]
      (m.readSize .q r.rsp) {r with rsp := r.rsp + 8} m := by
  retire_site 52 with ⟨.ret, 1⟩ using target

end Libp2p.PeerFind.X86_64
