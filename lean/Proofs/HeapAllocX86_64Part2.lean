import Proofs.HeapAllocX86_64Effects
namespace Libp2p.HeapAlloc.X86_64
open X86
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem instructionEffect42 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[42]! s = effect 42 s := by
  have op : instructions[42]! = ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect43 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[43]! s = effect 43 s := by
  have op : instructions[43]! = ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect44 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[44]! s = effect 44 s := by
  have op : instructions[44]! = ⟨.mov .q (.mem {base := some .r9}) (.reg .rax), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect45 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[45]! s = effect 45 s := by
  have op : instructions[45]! = ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect46 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[46]! s = effect 46 s := by
  have op : instructions[46]! = ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect47 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[47]! s = effect 47 s := by
  have op : instructions[47]! = ⟨.mov .q (.reg .rdx) (.imm 4294967296), 10⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect48 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[48]! s = effect 48 s := by
  have op : instructions[48]! = ⟨.bin .add .q (.reg .rdx) (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect49 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[49]! s = effect 49 s := by
  have op : instructions[49]! = ⟨.mov .q (.mem {base := some .rax}) (.reg .rdx), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect50 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[50]! s = effect 50 s := by
  have op : instructions[50]! = ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.imm (-1)), 8⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect51 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[51]! s = effect 51 s := by
  have op : instructions[51]! = ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.imm (-1)), 8⟩ := rfl
  rw [op]
  check_heap_alloc_step

private theorem back52 (s : Cpu) (grow seek split : Val) (running : s.ms = none) :
    step ⟨.jmp (.rel split), 2⟩ s = effectWith grow seek split 52 s :=
  ShellAddress.X86_64.jump s split 2 running

theorem instructionEffect52 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[52]! s = effect 52 s := by
  have op : instructions[52]! = ⟨.jmp (.rel (-64)), 2⟩ := rfl
  rw [op]
  exact back52 s (-37) (-34) (-64) running

theorem instructionEffect53 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[53]! s = effect 53 s := by
  have op : instructions[53]! = ⟨.mov .q (.mem {base := some .r11}) (.reg .rcx), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect54 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[54]! s = effect 54 s := by
  have op : instructions[54]! = ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1976}), 7⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect55 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[55]! s = effect 55 s := by
  have op : instructions[55]! = ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect56 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[56]! s = effect 56 s := by
  have op : instructions[56]! = ⟨.mov .q (.mem {base := some .rdi, disp := 1976}) (.reg .rax), 7⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect57 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[57]! s = effect 57 s := by
  have op : instructions[57]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect58 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[58]! s = effect 58 s := by
  have instr : instructions[58]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]

theorem instructionEffect59 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[59]! s = effect 59 s := by
  have op : instructions[59]! = ⟨.mov .q (.mem {base := some .rdx}) (.imm 0), 7⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect60 (s : Cpu) (running : s.ms = none) :
    X86.step instructions[60]! s = effect 60 s := by
  have op : instructions[60]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl
  rw [op]
  check_heap_alloc_step

theorem instructionEffect61 (s : Cpu) (running : s.ms = none) (passed : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[61]! s = effect 61 s := by
  have instr : instructions[61]! = ⟨.ret, 1⟩ := rfl
  rw [instr]
  simp [X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get, effect, effectWith, load,  Cpu.push, Cpu.setRip, Cpu.writeMem,
    Flags.addResult, Flags.subResult, BitVec.zero_sub, Value.trunc, Size.mask,
    BitVec.and_allOnes, Value.signExt, BitVec.signExtend_eq, Scale.toVal, BitVec.mul_comm,
    BitVec.add_assoc, passed]
  all_goals try simp only [show (18446744073709551615#64) = BitVec.allOnes 64 by decide,
    BitVec.and_allOnes, BitVec.xor_self, BitVec.and_self]
  all_goals try simp [Cpu.setReg]


end Libp2p.HeapAlloc.X86_64
