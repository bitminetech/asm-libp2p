import Proofs.ConnProposeMuxerX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnConnectedX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.OnConnected.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def test (s : Cpu) (x : Val) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax &&& x) s.undefBit.1 s.flags)).setRip (s.rip+6)

def mark (s : Cpu) (x : Val) (n : Val) : Cpu :=
  let v := s.regs.rax ||| x
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v).setRip (s.rip + n)

def shiftLeft (s : Cpu) : Cpu :=
  let a := s.regs.rcx
  let z := a <<< (32 : Nat)
  let (cf, s₁) := s.undefBit
  let (of, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  ((s₃.setFlags (Flags.shiftFlags .shl .q a z 32 cf of af s.flags)).setReg .q .rcx z).setRip (s.rip+4)

def combine (s : Cpu) (r : GPR) (x : Val) : Cpu :=
  let v := x ||| s.regs.rcx
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q r v).setRip (s.rip + 3)

def plus (s : Cpu) (r : GPR) (x y : Val) : Cpu :=
  ((s.setFlags (Flags.add .q x y s.flags)).setReg .q r (x+y)).setRip (s.rip+3)

def back : Val := -20

def effectWith (delta : Val) (i : Fin 41) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .r8 (s.regs.rdx+16) 4
  | 1 => (s.setReg .d .r9 (Value.trunc .d s.regs.r8)).setRip (s.rip + 3)
  | 2 => cmp s .q s.regs.r9 (s.mem.readSize .q (s.regs.rdi+1304)) 7
  | 3 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip+6+145) else s.setRip (s.rip+6)
  | 4 => ShellSize.X86_64.multiplied s .r9 s.regs.r9 1680 7
  | 5 =>
    let right := s.mem.readSize .q (s.regs.rdi+1296)
    ((s.setFlags (Flags.add .q s.regs.r9 right s.flags)).setReg .q .r9 (s.regs.r9 + right)).setRip (s.rip + 7)
  | 6 => plus s .rdi s.regs.rdi s.regs.r9
  | 7 => load s .r10 s.regs.rdi 3
  | 8 => OnStreamClose.X86_64.shiftRight32 s .r8
  | 9 => (s.setReg .d .rcx 1).setRip (s.rip+5)
  | 10 => shiftLeft s
  | 11 => combine s .r8 s.regs.r8
  | 12 => cmp s .q s.regs.r10 s.regs.r8 3
  | 13 => branch s .ne 104
  | 14 => load s .rax (s.regs.rdi+8) 4
  | 15 => test s 1024
  | 16 => branch s .ne 92
  | 17 => load s .r8 (s.regs.rdi+152) 7
  | 18 => cmp s .q s.regs.r8 740 7
  | 19 => branch s .a 70
  | 20 => plus s .rcx s.regs.rcx s.regs.rcx
  | 21 => combine s .r10 s.regs.r10
  | 22 => store s s.regs.rdi s.regs.r10 3
  | 23 => mark s 16 4
  | 24 => store s (s.regs.rdi+8) s.regs.rax 4
  | 25 => (s.setReg .q .rcx (s.regs.r8+28)).setRip (s.rip+4)
  | 26 => store s (s.regs.rdi+152) s.regs.rcx 7
  | 27 => store s (s.regs.rdi+1624) s.regs.rcx 7
  | 28 => (s.setReg .q .r9 (s.regs.rdi+s.regs.r8+160)).setRip (s.rip+8)
  | 29 => (s.setReg .d .rcx 28).setRip (s.rip+5)
  | 30 => zero s .rdx 2
  | 31 => cmp s .q s.regs.rdx s.regs.rcx 3
  | 32 => branch s .e 21
  | 33 => (s.setReg .q .r8 ((s.mem.read (s.regs.rsi + s.regs.rdx)).setWidth 64)).setRip (s.rip + 5)
  | 34 => ({s with mem := s.mem.write (s.regs.r9 + s.regs.rdx) (s.regs.r8.truncate 8)} : Cpu).setRip (s.rip + 4)
  | 35 => ((s.setFlags (Flags.add .q s.regs.rdx 1 s.flags)).setReg .q .rdx (s.regs.rdx + 1)).setRip (s.rip + 4)
  | 36 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + delta)
  | 37 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | 39 => zero s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

def effect := effectWith back

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store, test, mark, combine, plus, zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdx, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.bin .cmp .q (.reg .r9) (.mem {base := some .rdi, disp := 1304}), 7⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.jcc .ae 145, 6⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.imulr .q .r9 (.reg .r9) (some 1680), 7⟩ s = _
  rw [ShellSize.X86_64.mul_immediate _ _ _ _ _ running]; rfl

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 1296}), 7⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.bin .add .q (.reg .rdi) (.reg .r9), 3⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.reg .r10) (.mem {base := some .rdi}), 3⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.shift .shr .q (.reg .r8) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.shiftCount, shiftLeft, OnStreamClose.X86_64.shiftRight32, OnStreamClose.X86_64.advanced, Slot.high32, effect, effectWith]

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.shift .shl .q (.reg .rcx) (.imm8 32), 4⟩ s = _
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.shiftCount, shiftLeft, OnStreamClose.X86_64.shiftRight32, OnStreamClose.X86_64.advanced, Slot.high32, effect, effectWith]

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.bin .or .q (.reg .r8) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.jcc .ne 104, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.bin .test .q (.reg .rax) (.imm 1024), 6⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.jcc .ne 92, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 152}), 7⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.bin .cmp .q (.reg .r8) (.imm 740), 7⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.jcc .a 70, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.bin .add .q (.reg .rcx) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.bin .or .q (.reg .r10) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.mov .q (.mem {base := some .rdi}) (.reg .r10), 3⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.bin .or .q (.reg .rax) (.imm 16), 4⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.lea .q .rcx {base := some .r8, disp := 28}, 4⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.mov .q (.mem {base := some .rdi, disp := 152}) (.reg .rcx), 7⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.mov .q (.mem {base := some .rdi, disp := 1624}) (.reg .rcx), 7⟩ s = _
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.lea .q .r9 {base := some .rdi, index := some .r8, disp := 160}, 8⟩ s = _
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.mov .d (.reg .rcx) (.imm 28), 5⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ s = _
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.jcc .e 21, 2⟩ s = _
  rw [ShellSize.X86_64.conditional_branch _ _ _ _ running]; rfl

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.movx .zero .q .b .r8 (.mem {base := some .rsi, index := some .rdx}), 5⟩ s = _
  exact ConnProposeMuxer.X86_64.instructionEffect20 s running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.mov .b (.mem {base := some .r9, index := some .rdx}) (.reg .r8), 4⟩ s = _
  exact ConnProposeMuxer.X86_64.instructionEffect21 s running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩ s = _
  exact ConnProposeMuxer.X86_64.instructionEffect22 s running

private theorem jump36 (s : Cpu) (delta : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel delta), 2⟩ s = effectWith delta 36 s :=
  ShellAddress.X86_64.jump s delta 2 running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  have instr : instructions[36]! = ⟨.jmp (.rel back), 2⟩ := rfl
  exact (congrArg (fun op => step op s) instr).trans (jump36 s back running)

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[38]! s = effect 38 s := by
  have instr : instructions[38]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[40]! s = effect 40 s := by
  have instr : instructions[40]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect (i : Fin 41) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 38 ∨ i.val = 40 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact instructionEffect0 s running
  · exact instructionEffect1 s running
  · exact instructionEffect2 s running
  · exact instructionEffect3 s running
  · exact instructionEffect4 s running
  · exact instructionEffect5 s running
  · exact instructionEffect6 s running
  · exact instructionEffect7 s running
  · exact instructionEffect8 s running
  · exact instructionEffect9 s running
  · exact instructionEffect10 s running
  · exact instructionEffect11 s running
  · exact instructionEffect12 s running
  · exact instructionEffect13 s running
  · exact instructionEffect14 s running
  · exact instructionEffect15 s running
  · exact instructionEffect16 s running
  · exact instructionEffect17 s running
  · exact instructionEffect18 s running
  · exact instructionEffect19 s running
  · exact instructionEffect20 s running
  · exact instructionEffect21 s running
  · exact instructionEffect22 s running
  · exact instructionEffect23 s running
  · exact instructionEffect24 s running
  · exact instructionEffect25 s running
  · exact instructionEffect26 s running
  · exact instructionEffect27 s running
  · exact instructionEffect28 s running
  · exact instructionEffect29 s running
  · exact instructionEffect30 s running
  · exact instructionEffect31 s running
  · exact instructionEffect32 s running
  · exact instructionEffect33 s running
  · exact instructionEffect34 s running
  · exact instructionEffect35 s running
  · exact instructionEffect36 s running
  · exact instructionEffect37 s running
  · exact instructionEffect38 s running (returning (by decide))
  · exact instructionEffect39 s running
  · exact instructionEffect40 s running (returning (by decide))

end Libp2p.OnConnected.X86_64
