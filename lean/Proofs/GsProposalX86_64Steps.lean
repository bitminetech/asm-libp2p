import Requirements.GsProposalX86_64
import Proofs.ConnLiveX86_64
import Proofs.HandleX86_64Steps

namespace Libp2p.GsProposal.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store zero_reg32 return_step)
open Libp2p.Handle.X86_64 (shift)

def advance (s : Cpu) (n : Nat) : Cpu := s.setRip (s.rip + BitVec.ofNat 64 n)

def clear (s : Cpu) (r : GPR) : Cpu :=
  advance ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d r 0) 2

def effect (i : Fin 13) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => advance (s.setReg .q .rax (v12 s)) 7
  | 1 =>
    let right := v13 s
    advance ((s.setFlags (Flags.add .q s.regs.rax right s.flags)).setReg .q .rax (s.regs.rax + right)) 7
  | 2 => clear s .rcx
  | 3 =>
    let right := index s
    advance ((s.setFlags (Flags.sub .q s.regs.rax right s.flags)).setReg .q .rax (s.regs.rax - right)) 3
  | 4 =>
    advance (s.setReg .q .rax (if Cc.eval .b s.flags then s.regs.rcx else s.regs.rax)) 4
  | 5 => shift s .shl .rax 4 (s.regs.rax <<< (4 : Nat))
  | 6 => advance (s.setReg .q .rcx (s.rip + 29)) 7
  | 7 => advance (s.setReg .q .r8 (s.mem.readSize .q (s.regs.rcx + s.regs.rax))) 4
  | 8 => advance (s.setReg .q .r9 (s.mem.readSize .q (s.regs.rcx + s.regs.rax + 8))) 5
  | 9 => advance { s with mem := s.mem.writeSize .q (output s) s.regs.r8 } 3
  | 10 => advance { s with mem := s.mem.writeSize .q (output s + 8) s.regs.r9 } 4
  | 11 => clear s .rax
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option linter.unusedSimpArgs false in
theorem step_zero (s : Cpu) (live : s.ms = none) :
    step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 640}), 7⟩ s = _
  rw [mov_load _ _ _ _ _ live]
  rfl

set_option linter.unusedSimpArgs false in
theorem step_one (s : Cpu) (live : s.ms = none) :
    step instructions[1]! s = effect 1 s := by
  change step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 688}), 7⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, Flags.addResult,
    Value.trunc_q, effect, advance, v13, config]

theorem step_two (s : Cpu) (live : s.ms = none) :
    step instructions[2]! s = effect 2 s := zero_reg32 s .rcx 2 live

set_option linter.unusedSimpArgs false in
theorem step_three (s : Cpu) (live : s.ms = none) :
    step instructions[3]! s = effect 3 s := by
  change step ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, Flags.subResult,
    Value.trunc_q, effect, advance, index, input]

theorem step_four (s : Cpu) (live : s.ms = none) :
    step instructions[4]! s = effect 4 s := Libp2p.ConnLive.X86_64.clamp_step s live

set_option linter.unusedSimpArgs false in
theorem step_five (s : Cpu) (live : s.ms = none) :
    step instructions[5]! s = effect 5 s := by
  change step ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Regs.get, show Flags.shiftCount .q 4#8 = 4 by decide +kernel, Value.trunc_q, effect, shift,
    Libp2p.Slot.X86_64.advanced]

set_option linter.unusedSimpArgs false in
theorem step_six (s : Cpu) (live : s.ms = none) :
    step instructions[6]! s = effect 6 s := by
  change step ⟨.lea .q .rcx {ripRel := true, disp := 22}, 7⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, effect, advance, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem indexed_load (s : Cpu) (dst : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.mem {base := some .rcx, index := some .rax, disp}), n⟩ s =
      advance (s.setReg .q dst (s.mem.readSize .q (s.regs.rcx + s.regs.rax + disp))) n := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Scale.toVal, advance]

theorem step_seven (s : Cpu) (live : s.ms = none) :
    step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rcx, index := some .rax}), 4⟩ s = _
  simpa [effect] using indexed_load s .r8 0 4 live

theorem step_eight (s : Cpu) (live : s.ms = none) :
    step instructions[8]! s = effect 8 s := indexed_load s .r9 8 5 live

theorem step_nine (s : Cpu) (live : s.ms = none) :
    step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩ s = _
  rw [mov_store _ _ _ _ _ live]
  simp [effect, advance, output, Regs.get]

theorem step_ten (s : Cpu) (live : s.ms = none) :
    step instructions[10]! s = effect 10 s := mov_store s .r9 .rdx 8 4 live

theorem step_eleven (s : Cpu) (live : s.ms = none) :
    step instructions[11]! s = effect 11 s := zero_reg32 s .rax 2 live

theorem step_twelve (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[12]! s = effect 12 s := return_step s live target

end Libp2p.GsProposal.X86_64
