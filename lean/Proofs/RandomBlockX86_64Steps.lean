import Models.RandomBlockX86_64Trace
import Proofs.RandomBlockX86_64Grants

namespace Libp2p.RandomBlock.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

variable {b : Val} {d : Relocation} {s t : Cpu}

theorem fetch_step (e : Entry b d s) (i : Nat) (h : i < offsets.length)
    (pc : t.rip = b + word offsets[i]!) (live : t.ms = none)
    (stable : Rest (buffers b d s) (byteView s.mem) (byteView t.mem))
    (obs : operands (instructions d)[i]! t = some (touches (buffers b d s) i)) :
    Fetched b d (buffers b d s) i t := by
  refine ⟨h,pc,live,?_,?_,obs⟩
  · intro j hj
    have eq : (byteView t.mem).cells (b + word j) = (byteView s.mem).cells (b + word j) :=
      stable.frame _ (e.valid.outside e.valid.wrapper e.valid.stackText j hj) (e.valid.away e.valid.wrapper e.valid.inputText j hj)
    have hr : (byteView t.mem).read8 (b + word j) = (byteView s.mem).read8 (b + word j) := by
      unfold Arm64.Memory.read8
      rw [eq]
    exact hr.trans (e.code j hj)
  · have map := congrArg (fun l : List (Option Instr) => l[i]?) (image_decode d)
    have fit : i < (instructions d).length := h
    simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem fit,
      Option.map_some] at map
    simpa only [getElem!_pos, h, fit] using Option.some.inj map

theorem preserved (s : Cpu) (sp a p : Val) (j : Fin 6) :
    ({s.regs with rsp := sp, rax := a, rdi := p} : Regs).get (savedReg j) =
      s.regs.get (savedReg j) := by
  interval_cases j <;> rfl

private theorem mask64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem reserve (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp - 72} ∧ t.mem = s.mem ∧ t.rip = s.rip + 4 ∧
    t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState]

set_option linter.unusedSimpArgs false in
theorem increment (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ s
    t.regs = {s.regs with rax := s.regs.rax + 1} ∧ t.mem = s.mem ∧ t.rip = s.rip + 4 ∧
    t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.add, Flags.addResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState]

set_option linter.unusedSimpArgs false in
theorem putCount (s : Cpu) (live : s.ms = none) (off : Val) :
    let t := step ⟨.mov .q (.mem {base := some .rdi, disp := off}) (.reg .rax), 4⟩ s
    t.regs = s.regs ∧ t.mem = s.mem.writeSize .q (s.regs.rdi + off) s.regs.rax ∧
    t.rip = s.rip + 4 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, mask64, Regs.get, platformState]

set_option linter.unusedSimpArgs false in
theorem putImmediate (s : Cpu) (live : s.ms = none) (off v : Val) (width : Nat) :
    let t := step ⟨.mov .q (.mem {base := some .rsp, disp := off}) (.imm v), width⟩ s
    t.regs = s.regs ∧ t.mem = s.mem.writeSize .q (s.regs.rsp + off) v ∧
    t.rip = s.rip + word width ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, mask64, Regs.get, platformState, word]

set_option linter.unusedSimpArgs false in
theorem putWord (s : Cpu) (live : s.ms = none) (off : Val) :
    let t := step ⟨.mov .q (.mem {base := some .rsp, disp := off}) (.reg .rax), 5⟩ s
    t.regs = s.regs ∧ t.mem = s.mem.writeSize .q (s.regs.rsp + off) s.regs.rax ∧
    t.rip = s.rip + 5 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, mask64, Regs.get, platformState]

set_option linter.unusedSimpArgs false in
theorem loadWord (s : Cpu) (live : s.ms = none) (src : GPR) (off : Val) (width : Nat) :
    let t := step ⟨.mov .q (.reg .rax) (.mem {base := some src, disp := off}), width⟩ s
    t.regs = {s.regs with rax := s.mem.readSize .q (s.regs.get src + off)} ∧ t.mem = s.mem ∧
    t.rip = s.rip + word width ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc, Size.mask, mask64, Regs.get, Regs.set, platformState, word]

set_option linter.unusedSimpArgs false in
theorem pointToFrame (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ s
    t.regs = {s.regs with rdi := s.regs.rsp} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 3 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask, mask64, Regs.get, Regs.set, platformState]

set_option linter.unusedSimpArgs false in
theorem enter (s : Cpu) (live : s.ms = none) (disp : Val)
    (target : canonical (s.rip + 5 + disp) = true) :
    let t := step ⟨.call (.rel disp), 5⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp - 8} ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) ∧
    t.rip = s.rip + 5 + disp ∧ t.ms = none ∧ platformState t = platformState s := by
  change canonical (s.rip + 5#64 + disp) = true at target
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.push, Cpu.setReg, Cpu.writeMem, Cpu.setRip,
    Regs.get, Regs.set, target, Value.writeView, Value.trunc, Size.mask, platformState]

end Libp2p.RandomBlock.X86_64
