import Proofs.QEvDropX86_64Access
namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)


set_option maxRecDepth 12000
set_option maxHeartbeats 900000

open VarintLength.X86_64 (RelatedPatch ReadEq StateEq may_readN writeN_commute)

private theorem locally_read_same {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (p : Val)
    (disjoint : ∀ j < 8, p + BitVec.ofNat 64 j ≠ a) :
    m.readSize .q p = s.mem.readSize .q p := by
  apply may_readN
  intro j hj
  rw [memory, Mem.read_write_ne _ _ _ _ (disjoint j hj)]


private theorem branch_state (s : Cpu) (running : s.ms = none) (disp : Val) :
    step ⟨.call (.rel disp), 5⟩ s =
    if canonical (s.rip + 5#64 + disp) then
      { s with
        rip := s.rip + 5#64 + disp
        regs := {s.regs with rsp := s.regs.rsp - 8#64}
        mem := s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) }
    else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.push, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, Value.writeView]


private theorem peer_call {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none) (disp : Val)
    (away : ∀ j < 8, a ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    RelatedPatch (step ⟨.call (.rel disp), 5⟩ s) (step ⟨.call (.rel disp), 5⟩ t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  rw [clean, branch_state s running, branch_state {s with mem} running]
  change RelatedPatch (if canonical (s.rip + 5#64 + disp) then _ else _)
    (if canonical (s.rip + 5#64 + disp) then _ else _) a b
  split
  · exact ⟨rfl, writeN_commute bytes _ _ _ away⟩
  · simp only [RelatedPatch, Cpu.halt, running]
    exact ⟨True.intro, bytes⟩


private theorem peer_return {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (away : ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 j ≠ a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ t) a b := by
  let mem := t.mem
  have clean : t = {s with mem} := related.1
  have bytes : ReadEq mem (s.mem.write a b) := related.2
  rw [clean, VarintLength.X86_64.return_mem_change s mem running (locally_read_same bytes _ away)]
  refine ⟨rfl, ?_⟩
  have unchanged : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  change ReadEq mem ((step ⟨.ret, 1⟩ s).mem.write a b)
  rw [unchanged]
  exact bytes


def NoTouch (s : Cpu) (site : Fin 26) (peer : Val) : Prop :=
  let event := observed s instructions[site.val]!
  (∀ p n, event.read = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ peer) ∧
  (∀ p n, event.write = some (p, n) → ∀ i < n, peer ≠ p + BitVec.ofNat 64 i)

private theorem readPatched {m m' : Mem} {a p : Val} {b : BitVec 8} {n : Nat}
    (memory : ReadEq m' (m.write a b))
    (spares : ∀ i < n, p + BitVec.ofNat 64 i ≠ a) :
    m'.readN p n = m.readN p n := by
  apply may_readN
  intro i hi
  rw [memory, Mem.read_write_ne _ _ _ _ (spares i hi)]

private theorem fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes


set_option linter.unusedSimpArgs false

private theorem instruction_patch {s t : Cpu} {peer : Val} {b : BitVec 8} (site : Fin 26)
    (related : RelatedPatch s t peer b) (live : s.ms = none) (spares : NoTouch s site peer) :
    RelatedPatch (step instructions[site.val]! s) (step instructions[site.val]! t) peer b := by
  let memory := t.mem
  have shape : t = {s with mem := memory} := related.1
  have bytes : ReadEq memory (s.mem.write peer b) := related.2
  have cases : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 ∨ site = 14 ∨ site = 15 ∨ site = 16 ∨ site = 17 ∨ site = 18 ∨ site = 19 ∨ site = 20 ∨ site = 21 ∨ site = 22 ∨ site = 23 ∨ site = 24 ∨ site = 25 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change RelatedPatch (step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ s) (step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ s) (step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    have input := readPatched bytes spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, input, bytes]
  · change RelatedPatch (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ s) (step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    have input := readPatched bytes spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, input, bytes]
  · change RelatedPatch (step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s) (step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s) (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.jcc .e 15, 2⟩ s) (step ⟨.jcc .e 15, 2⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
    all_goals repeat' split
    all_goals first | rfl | exact bytes | exact ⟨rfl,bytes⟩
  · change RelatedPatch (step ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ s) (step ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.jcc .ae 10, 2⟩ s) (step ⟨.jcc .ae 10, 2⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
    all_goals repeat' split
    all_goals first | rfl | exact bytes | exact ⟨rfl,bytes⟩
  · change RelatedPatch (step ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, index := some .rcx, disp := 24}), 5⟩ s) (step ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, index := some .rcx, disp := 24}), 5⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rdi, index := some .rcx, disp := 24}), 5⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    have input := readPatched bytes spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, input, bytes]
  · change RelatedPatch (step ⟨.un .dec .q (.reg .rsi), 3⟩ s) (step ⟨.un .dec .q (.reg .rsi), 3⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.jmp (.rel (-20)), 2⟩ s) (step ⟨.jmp (.rel (-20)), 2⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
    all_goals repeat' split
    all_goals first | rfl | exact bytes | exact ⟨rfl,bytes⟩
  · change RelatedPatch (step ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩ s) (step ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rdx), 4⟩ s) (step ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rdx), 4⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rdx), 4⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite]
    exact writeN_commute bytes _ _ _ spare
  · change RelatedPatch (step ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩ s) (step ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rsp}) (.imm 1), 8⟩ s) (step ⟨.mov .q (.mem {base := some .rsp}) (.imm 1), 8⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.mem {base := some .rsp}) (.imm 1), 8⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite]
    exact writeN_commute bytes _ _ _ spare
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩ s) (step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite]
    exact writeN_commute bytes _ _ _ spare
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 262168), 9⟩ s) (step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 262168), 9⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 262168), 9⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite]
    exact writeN_commute bytes _ _ _ spare
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ s) (step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite]
    exact writeN_commute bytes _ _ _ spare
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 24), 9⟩ s) (step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 24), 9⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 24), 9⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite]
    exact writeN_commute bytes _ _ _ spare
  · change RelatedPatch (step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ s) (step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ t) peer b
    have spare : Copy.X86_64.Spares (peer,b) (observed s ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩) := spares
    simp [Copy.X86_64.Spares, observed, VarintPut.X86_64.observe, Ea.addr, Ea.offset, Regs.get, Scale.toVal] at spare
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite]
    exact writeN_commute bytes _ _ _ spare
  · change RelatedPatch (step ⟨.mov .q (.reg .rdx) (.reg .rdi), 3⟩ s) (step ⟨.mov .q (.reg .rdx) (.reg .rdi), 3⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ s) (step ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · change RelatedPatch (step ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ s) (step ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · exact peer_call related live (-81801#64) (spares.2 _ _ rfl)
  · change RelatedPatch (step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s) (step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ t) peer b
    rw [shape]
    simp [RelatedPatch, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readMem,
      Cpu.setRipChecked, Cpu.halt, Cpu.undefBit, Cpu.writeMem, Regs.get, Ea.addr, Ea.offset, Scale.toVal,
      Mem.readSize, Size.bytes, Value.trunc, Size.mask, fullMask, apply_ite, bytes]
  · exact peer_return related live (spares.1 _ _ rfl)

private theorem fetch_peer {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (outside : ¬ Span base image.length a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (fun hit => outside ⟨i, List.mem_range.mp member, hit.symm⟩)]
  unfold fetch
  rw [pc, bytes]

def CodeSafe (base a : Val) :=
  ¬ Span base image.length a ∧ ¬ Span (callee base) Copy.X86_64.image.length a

def Spared (event : VarintPut.X86_64.Observation) (a : Val) :=
  Copy.X86_64.Spares (a,0) event

private theorem observationMem (s : Cpu) (m : Mem) (inst : Instr) :
    observed {s with mem := m} inst = observed s inst := by
  unfold observed
  split <;> first | rfl | exact VarintPut.X86_64.observe_mem _ _ _

theorem Step.patch {base : Val} {s after patched : Cpu} {event : VarintPut.X86_64.Observation}
    {a : Val} {b : BitVec 8} (current : Step base s after event)
    (related : RelatedPatch s patched a b) (code : CodeSafe base a) (data : Spared event a) :
    ∃ next, Step base patched next event ∧ RelatedPatch after next a b := by
  cases current with
  | caller i running pc fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have pc' := (congrArg Cpu.rip related.1).trans pc
    have fetched' := (fetch_peer related code.1).trans fetched
    have seen : observed patched instructions[i.val]! = observed s instructions[i.val]! := by
      rw [related.1, observationMem]
    refine ⟨step instructions[i.val]! patched, ?_, instruction_patch i related running data⟩
    rw [← seen]
    exact .caller i running' pc' fetched'
  | copy i running pc fetched =>
    have running' : patched.ms = none := (congrArg Cpu.ms related.1).trans running
    have pc' := (congrArg Cpu.rip related.1).trans pc
    have outside : Copy.X86_64.SparesImage (callee base) (a,b) :=
      fun j hj eq => code.2 ⟨j,hj,eq.symm⟩
    have fetched' := (Copy.X86_64.fetch_patch (s := s) (t := patched) (w := (a,b)) related outside).trans fetched
    have observed : VarintPut.X86_64.observe patched Copy.X86_64.instructions[i.val]! =
        VarintPut.X86_64.observe s Copy.X86_64.instructions[i.val]! := by
      rw [related.1, VarintPut.X86_64.observe_mem]
    refine ⟨step Copy.X86_64.instructions[i.val]! patched, ?_,
      Copy.X86_64.stepPatch i related running data⟩
    rw [← observed]
    exact .copy i running' pc' fetched'

end Libp2p.QEvDrop.X86_64
