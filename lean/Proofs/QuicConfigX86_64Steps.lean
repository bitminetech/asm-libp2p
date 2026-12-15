import Proofs.BehaviourPenaltyX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.QuicConfigX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.QuicConfig.X86_64
open X86
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def clearBit (s : Cpu) (x : Val) (n : Val) : Cpu :=
  let v := s.regs.rax &&& x
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v).setRip (s.rip + n)

def effect (i : Fin 46) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => store s (s.regs.rsi+0) 192 7
  | 1 => store s (s.regs.rsi+8) 1 8
  | 2 => load s .rax (s.regs.rdi+8) 4
  | 3 => store s (s.regs.rsi+16) s.regs.rax 4
  | 4 => load s .rax (s.regs.rdi+16) 4
  | 5 => store s (s.regs.rsi+24) s.regs.rax 4
  | 6 => load s .rax (s.regs.rdi+24) 4
  | 7 => store s (s.regs.rsi+32) s.regs.rax 4
  | 8 => load s .rax (s.regs.rdi+32) 4
  | 9 => store s (s.regs.rsi+40) s.regs.rax 4
  | 10 => load s .rax (s.regs.rdi+40) 4
  | 11 => store s (s.regs.rsi+48) s.regs.rax 4
  | 12 => load s .rax (s.regs.rdi+88) 4
  | 13 => store s (s.regs.rsi+56) s.regs.rax 4
  | 14 => load s .rax (s.regs.rdi+96) 4
  | 15 => store s (s.regs.rsi+64) s.regs.rax 4
  | 16 => load s .rax (s.regs.rdi+712) 7
  | 17 => store s (s.regs.rsi+72) s.regs.rax 4
  | 18 => load s .rax (s.regs.rdi+720) 7
  | 19 => store s (s.regs.rsi+80) s.regs.rax 4
  | 20 => load s .rax (s.regs.rdi+184) 7
  | 21 => store s (s.regs.rsi+88) s.regs.rax 4
  | 22 => load s .rax (s.regs.rdi+728) 7
  | 23 => store s (s.regs.rsi+96) s.regs.rax 4
  | 24 => load s .rax (s.regs.rdi+736) 7
  | 25 => store s (s.regs.rsi+104) s.regs.rax 4
  | 26 => load s .rax (s.regs.rdi+744) 7
  | 27 => store s (s.regs.rsi+112) s.regs.rax 4
  | 28 => load s .rax (s.regs.rdi+752) 7
  | 29 => store s (s.regs.rsi+120) s.regs.rax 4
  | 30 => load s .rax (s.regs.rdi+768) 7
  | 31 => ((s.setFlags (Flags.add .q s.regs.rax 16384 s.flags)).setReg .q .rax (s.regs.rax+16384)).setRip (s.rip+6)
  | 32 => store s (s.regs.rsi+128) s.regs.rax 7
  | 33 => load s .rax (s.regs.rdi+704) 7
  | 34 => BehaviourPenalty.X86_64.shiftHalf s
  | 35 => clearBit s 1 4
  | 36 => store s (s.regs.rsi+136) s.regs.rax 7
  | 37 => load s .rax (s.regs.rdi+760) 7
  | 38 => store s (s.regs.rsi+144) s.regs.rax 7
  | 39 => store s (s.regs.rsi+152) 0 11
  | 40 => store s (s.regs.rsi+160) 0 11
  | 41 => store s (s.regs.rsi+168) 0 11
  | 42 => store s (s.regs.rsi+176) 0 11
  | 43 => store s (s.regs.rsi+184) 0 11
  | 44 => zero s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

private theorem widthMask : 18446744073709551615#64 = BitVec.allOnes 64 := by decide

local macro "solveStep " run:term : tactic => `(tactic| (have live := $run; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store, clearBit, zero, cmp, Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc]
    <;> try simp only [widthMask, BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self, and_self, true_and]))

theorem instructionEffect0 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[0]! s = effect 0 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.imm 192), 7⟩ s = _
  solveStep running

theorem instructionEffect1 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[1]! s = effect 1 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 1), 8⟩ s = _
  solveStep running

theorem instructionEffect2 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[2]! s = effect 2 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩ s = _
  solveStep running

theorem instructionEffect3 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[3]! s = effect 3 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect4 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[4]! s = effect 4 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ s = _
  solveStep running

theorem instructionEffect5 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[5]! s = effect 5 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect6 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[6]! s = effect 6 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ s = _
  solveStep running

theorem instructionEffect7 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[7]! s = effect 7 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect8 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[8]! s = effect 8 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩ s = _
  solveStep running

theorem instructionEffect9 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[9]! s = effect 9 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect10 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[10]! s = effect 10 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}), 4⟩ s = _
  solveStep running

theorem instructionEffect11 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[11]! s = effect 11 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect12 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[12]! s = effect 12 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}), 4⟩ s = _
  solveStep running

theorem instructionEffect13 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[13]! s = effect 13 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 56}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect14 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[14]! s = effect 14 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 96}), 4⟩ s = _
  solveStep running

theorem instructionEffect15 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[15]! s = effect 15 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 64}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect16 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[16]! s = effect 16 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 712}), 7⟩ s = _
  solveStep running

theorem instructionEffect17 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[17]! s = effect 17 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 72}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect18 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[18]! s = effect 18 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 720}), 7⟩ s = _
  solveStep running

theorem instructionEffect19 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[19]! s = effect 19 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 80}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect20 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[20]! s = effect 20 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 184}), 7⟩ s = _
  solveStep running

theorem instructionEffect21 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[21]! s = effect 21 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 88}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect22 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[22]! s = effect 22 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 728}), 7⟩ s = _
  solveStep running

theorem instructionEffect23 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[23]! s = effect 23 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 96}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect24 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[24]! s = effect 24 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 736}), 7⟩ s = _
  solveStep running

theorem instructionEffect25 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[25]! s = effect 25 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 104}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect26 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[26]! s = effect 26 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 744}), 7⟩ s = _
  solveStep running

theorem instructionEffect27 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[27]! s = effect 27 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 112}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect28 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[28]! s = effect 28 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 752}), 7⟩ s = _
  solveStep running

theorem instructionEffect29 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[29]! s = effect 29 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 120}) (.reg .rax), 4⟩ s = _
  solveStep running

theorem instructionEffect30 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[30]! s = effect 30 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 768}), 7⟩ s = _
  solveStep running

theorem instructionEffect31 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[31]! s = effect 31 s := by
  change step ⟨.bin .add .q (.reg .rax) (.imm 16384), 6⟩ s = _
  solveStep running

theorem instructionEffect32 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[32]! s = effect 32 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 128}) (.reg .rax), 7⟩ s = _
  solveStep running

theorem instructionEffect33 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[33]! s = effect 33 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 704}), 7⟩ s = _
  solveStep running

theorem instructionEffect34 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[34]! s = effect 34 s := by
  change step ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩ s = _
  exact BehaviourPenalty.X86_64.shiftHalf_step s running

theorem instructionEffect35 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[35]! s = effect 35 s := by
  change step ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩ s = _
  solveStep running

theorem instructionEffect36 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[36]! s = effect 36 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 136}) (.reg .rax), 7⟩ s = _
  solveStep running

theorem instructionEffect37 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[37]! s = effect 37 s := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 760}), 7⟩ s = _
  solveStep running

theorem instructionEffect38 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[38]! s = effect 38 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 144}) (.reg .rax), 7⟩ s = _
  solveStep running

theorem instructionEffect39 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[39]! s = effect 39 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 152}) (.imm 0), 11⟩ s = _
  solveStep running

theorem instructionEffect40 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[40]! s = effect 40 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 160}) (.imm 0), 11⟩ s = _
  solveStep running

theorem instructionEffect41 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[41]! s = effect 41 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 168}) (.imm 0), 11⟩ s = _
  solveStep running

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 176}) (.imm 0), 11⟩ s = _
  solveStep running

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  change step ⟨.mov .q (.mem {base := some .rsi, disp := 184}) (.imm 0), 11⟩ s = _
  solveStep running

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = _
  solveStep running

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[45]! s = effect 45 s := by
  have instr : instructions[45]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, load, store,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect (i : Fin 46) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 45 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact instructionEffect38 s running
  · exact instructionEffect39 s running
  · exact instructionEffect40 s running
  · exact instructionEffect41 s running
  · exact instructionEffect42 s running
  · exact instructionEffect43 s running
  · exact instructionEffect44 s running
  · exact instructionEffect45 s running (returning (by decide))

end Libp2p.QuicConfig.X86_64
