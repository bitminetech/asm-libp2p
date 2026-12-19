import Proofs.ShuffleX86_64Invoke
import Proofs.ShuffleX86_64Fetch
import Proofs.ShuffleAccess

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported (CellsOnRange caller_region_contains_offset)
def execute (d : Relocation) (j : Nat) (s : Cpu) := step (instructions d)[j]! s

theorem preserveText (b : Val) (d : Relocation) (m t : Mem) (code : codeAt b d m)
    (same : CellsOnRange (byteView t) (byteView m) b 101) : codeAt b d t := by
  intro j hj
  refine Eq.trans ?_ (code _ hj)
  change (byteView t).read8 _ = (byteView m).read8 _
  unfold Arm64.Memory.read8
  rw [same j hj]

private theorem mask64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem effect0 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 0 s = ((s.setFlags (Flags.sub .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp - 40)).setRip (s.rip+4) := by
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect1 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 1 s = (s.setReg .q .rax (s.mem.readSize .q s.regs.rsi)).setRip (s.rip+3) := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect2 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 2 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsi+8))).setRip (s.rip+4) := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect3 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 3 s = (s.setReg .q .rax (s.regs.rdi + s.regs.rax * 4)).setRip (s.rip+4) := by
  change step ⟨.lea .q .rax {base := some .rdi, index := some .rax, scale := .s4}, 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect4 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 4 s = (s.writeMem .q (s.regs.rsp+8) s.regs.rdx).setRip (s.rip+5) := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx), 5⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect5 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 5 s = (s.writeMem .q (s.regs.rsp+16) s.regs.rax).setRip (s.rip+5) := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect6 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 6 s = (s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setRip (s.rip+4) := by
  change step ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect7 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 7 s = if Cc.eval .be s.flags then s.setRipChecked (s.rip+2+58) else s.setRip (s.rip+2) := by
  change step ⟨.jcc .be 58, 2⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect8 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 8 s = (s.writeMem .q (s.regs.rsp) s.regs.rcx).setRip (s.rip+4) := by
  change step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect9 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 9 s = ((s.setFlags (Flags.sub .q s.regs.rcx 1 s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip+4) := by
  change step ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect10 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 10 s = (s.writeMem .q (s.regs.rsp+24) s.regs.rcx).setRip (s.rip+5) := by
  change step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect11 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 11 s = (s.setReg .q .rdi (s.mem.readSize .q (s.regs.rsp+8))).setRip (s.rip+5) := by
  change step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect12 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 12 s = (s.setReg .q .rsi (s.regs.rsp)).setRip (s.rip+3) := by
  change step ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect14 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 14 s = (s.setReg .q .rdx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip+4) := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect15 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 15 s = (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsp+16))).setRip (s.rip+5) := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect16 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 16 s = (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rsp+24))).setRip (s.rip+5) := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect17 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 17 s = (s.setReg .d .r8 (s.mem.readSize .d (s.regs.rax+s.regs.rdx*4))).setRip (s.rip+4) := by
  change step ⟨.mov .d (.reg .r8) (.mem {base := some .rax, index := some .rdx, scale := .s4}), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect18 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 18 s = (s.setReg .d .r9 (s.mem.readSize .d (s.regs.rax+s.regs.rcx*4))).setRip (s.rip+4) := by
  change step ⟨.mov .d (.reg .r9) (.mem {base := some .rax, index := some .rcx, scale := .s4}), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect19 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 19 s = (s.writeMem .d (s.regs.rax+s.regs.rdx*4) (s.regs.r9 &&& 4294967295#64)).setRip (s.rip+4) := by
  change step ⟨.mov .d (.mem {base := some .rax, index := some .rdx, scale := .s4}) (.reg .r9), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect20 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 20 s = (s.writeMem .d (s.regs.rax+s.regs.rcx*4) (s.regs.r8 &&& 4294967295#64)).setRip (s.rip+4) := by
  change step ⟨.mov .d (.mem {base := some .rax, index := some .rcx, scale := .s4}) (.reg .r8), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect21 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 21 s = s.setRipChecked (s.rip+2+(-64)) := by
  change step ⟨.jmp (.rel (-64)), 2⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect22 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 22 s = (s.setReg .q .rax (0)).setRip (s.rip+7) := by
  change step ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]

theorem effect23 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 23 s = ((s.setFlags (Flags.add .q s.regs.rsp 40 s.flags)).setReg .q .rsp (s.regs.rsp + 40)).setRip (s.rip+4) := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,Scale.toVal,
    mask64,Flags.addResult,Flags.subResult]


end Libp2p.Shuffle.X86_64
