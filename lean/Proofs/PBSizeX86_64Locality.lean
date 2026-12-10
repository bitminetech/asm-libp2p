import Proofs.PBSizeX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.PBSize.X86_64

open X86
open Libp2p.VarintLength.X86_64
  (ReadEq RelatedPatch StateEq applyStateWrites may_readN writeN_commute
    return_mem_change applyStateWrites_append ambient return_effect)

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem read_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (address : Val)
    (apart : Outside address 8 a) :
    m.readSize .q address = s.mem.readSize .q address := by
  apply may_readN
  intro i inside
  rw [memory, Mem.read_write_ne _ _ _ _ (apart i inside)]

set_option linter.unusedSimpArgs false in
private theorem load_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (dst : GPR) (addr : Ea) (len : Nat) (unlocked : addr.lock = false) (unsegmented : addr.seg = none)
    (apart : Outside (addr.addr s (s.rip + BitVec.ofNat 64 len)) 8 a) :
    RelatedPatch (step ⟨.mov .q (.reg dst) (.mem addr), len⟩ s)
      (step ⟨.mov .q (.reg dst) (.mem addr), len⟩ {s with mem := m}) a b := by
  have value := read_peer memory _ apart
  simp [Ea.addr, Ea.offset, Cpu.getReg, unsegmented] at value
  simp [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, unlocked, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip,
    Cpu.setReg, Ea.addr, Ea.offset, Cpu.getReg, unsegmented, value, RelatedPatch, memory]

set_option linter.unusedSimpArgs false in

private theorem store_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (size : Size) (dst : Ea) (src : Operand) (len : Nat)
    (unlocked : dst.lock = false) (notMem : src.isMem = false)
    (apart : Outside (dst.addr s (s.rip + BitVec.ofNat 64 len)) size.bytes a) :
    RelatedPatch (step ⟨.mov size (.mem dst) src, len⟩ s)
      (step ⟨.mov size (.mem dst) src, len⟩ {s with mem := m}) a b := by
  cases src with
  | mem => simp [Operand.isMem] at notMem
  | reg r high8 =>
    simp [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, unlocked, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.getReg,
      RelatedPatch, Mem.writeSize, Ea.addr, Ea.offset, Cpu.getReg]
    exact writeN_commute memory _ _ _ (fun i hi => (apart i hi).symm)
  | imm n =>
    simp [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, unlocked, running, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      RelatedPatch, Mem.writeSize, Ea.addr, Ea.offset, Cpu.getReg]
    exact writeN_commute memory _ _ _ (fun i hi => (apart i hi).symm)

private theorem return_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (apart : Outside s.regs.rsp 8 a) :
    RelatedPatch (step ⟨.ret, 1⟩ s) (step ⟨.ret, 1⟩ {s with mem := m}) a b := by
  rw [return_mem_change s m running (read_peer memory _ apart)]
  have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
    simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
    split <;> rfl
  exact ⟨rfl, by change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b); rw [same]; exact memory⟩


private theorem fin_cases (i : Fin 23) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by
  have value : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨
      i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨
      i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 := by omega
  rcases value with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))))))))))))))))))

set_option linter.unusedSimpArgs false in
private theorem eval_peer {s : Cpu} {m : Mem} {a : Val} {b : BitVec 8}
    (memory : ReadEq m (s.mem.write a b)) (running : s.ms = none)
    (i : Fin 23) (apart : ∀ p, access s.regs i = some p → Outside p 8 a) :
    RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! {s with mem := m}) a b := by
  rcases fin_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact load_peer memory running .r8 {base := some .rdi} 3 rfl rfl (by simpa [Ea.addr, Ea.offset, Cpu.getReg, Regs.get] using apart _ rfl)
  · exact load_peer memory running .r9 {base := some .rsi} 3 rfl rfl (by simpa [Ea.addr, Ea.offset, Cpu.getReg, Regs.get] using apart _ rfl)
  · change RelatedPatch (step ⟨.shift .shl .q (.reg .r8) (.imm8 3), 4⟩ s)
      (step ⟨.shift .shl .q (.reg .r8) (.imm8 3), 4⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.bin .or .q (.reg .r8) (.imm 2), 4⟩ s)
      (step ⟨.bin .or .q (.reg .r8) (.imm 2), 4⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s)
      (step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ s)
      (step ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩ s)
      (step ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.jcc .b 9, 2⟩ s) (step ⟨.jcc .b 9, 2⟩ {s with mem := m}) a b
    by_cases taken : Cc.b.eval s.flags = true <;>
      by_cases valid : canonical (s.rip + 2#64 + 9#64) = true <;>
      simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
        taken, valid, RelatedPatch, memory]
  · change RelatedPatch (step ⟨.shift .shr .q (.reg .r8) (.imm8 7), 4⟩ s)
      (step ⟨.shift .shr .q (.reg .r8) (.imm8 7), 4⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.un .inc .q (.reg .rcx), 3⟩ s)
      (step ⟨.un .inc .q (.reg .rcx), 3⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.jmp (.rel (-18)), 2⟩ s)
      (step ⟨.jmp (.rel (-18)), 2⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ s)
      (step ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.jcc .b 9, 2⟩ s) (step ⟨.jcc .b 9, 2⟩ {s with mem := m}) a b
    by_cases taken : Cc.b.eval s.flags = true <;>
      by_cases valid : canonical (s.rip + 2#64 + 9#64) = true <;>
      simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
        taken, valid, RelatedPatch, memory]
  · change RelatedPatch (step ⟨.shift .shr .q (.reg .r10) (.imm8 7), 4⟩ s)
      (step ⟨.shift .shr .q (.reg .r10) (.imm8 7), 4⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.un .inc .q (.reg .rcx), 3⟩ s)
      (step ⟨.un .inc .q (.reg .rcx), 3⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.jmp (.rel (-18)), 2⟩ s)
      (step ⟨.jmp (.rel (-18)), 2⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ s)
      (step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · change RelatedPatch (step ⟨.jcc .b 6, 2⟩ s) (step ⟨.jcc .b 6, 2⟩ {s with mem := m}) a b
    by_cases taken : Cc.b.eval s.flags = true <;>
      by_cases valid : canonical (s.rip + 2#64 + 6#64) = true <;>
      simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
        taken, valid, RelatedPatch, memory]
  · exact store_peer memory running .q {base := some .rdx} (.reg .r9) 3 rfl rfl (by simpa [Ea.addr, Ea.offset, Cpu.getReg, Regs.get] using apart _ rfl)
  · change RelatedPatch (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s)
      (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · exact return_peer memory running (apart _ rfl)
  · change RelatedPatch (step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ s)
      (step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ {s with mem := m}) a b
    simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, RelatedPatch] <;>
      repeat' first | assumption | (split <;> simp_all only [Cpu.setRip, Cpu.halt, true_and])
  · exact return_peer memory running (apart _ rfl)

theorem fetch_peer {base a : Val} {s t : Cpu} {b : BitVec 8}
    (related : RelatedPatch s t a b) (code : Outside base image.length a) :
    fetch base t = fetch base s := by
  have rip : t.rip = s.rip := (congrArg Cpu.rip related.1).trans rfl
  have resident : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (code i (List.mem_range.mp member))]
  simp only [fetch, rip, resident]

theorem Observed.patch {base a : Val} {s t peer : Cpu} {trace} (run : Observed base trace s t)
    (b : BitVec 8) (safe : Safe base trace a) (initial : RelatedPatch s peer a b) :
    ∃ final, Observed base trace peer final ∧ RelatedPatch t final a b := by
  induction run generalizing peer with
  | refl => exact ⟨peer, .refl _, initial⟩
  | @next i s mid final tail head rest ih =>
    cases head with
    | exec pc running fetched =>
      have known := initial.1
      have next := eval_peer initial.2 running i (safe.2 _ List.mem_cons_self)
      have next' : RelatedPatch (step instructions[i.val]! s) (step instructions[i.val]! peer) a b := by
        rwa [← congrArg (step instructions[i.val]!) known] at next
      have remains : Safe base tail a := ⟨safe.1, fun e h => safe.2 e (List.mem_cons_of_mem _ h)⟩
      obtain ⟨result, replay, patched⟩ := ih remains next'
      have stepHere := StepAt.exec (s := peer) ((congrArg Cpu.rip known).trans (show ({s with mem := peer.mem} : Cpu).rip = _ from pc))
        ((congrArg Cpu.ms known).trans (show ({s with mem := peer.mem} : Cpu).ms = none from running)) ((fetch_peer initial safe.1).trans fetched)
      have ptrs : access peer.regs i = access s.regs i :=
        (congrArg (fun cpu : Cpu => access cpu.regs i) known).trans rfl
      rw [← ptrs]
      exact ⟨result, .next stepHere replay, patched⟩

theorem Observed.patches {base : Val} {s t : Cpu} {trace} (run : Observed base trace s t)
    (writes : Writes) (safe : ∀ w ∈ writes, Safe base trace w.1) :
    ∃ final, Observed base trace (applyStateWrites s writes) final ∧
      StateEq (applyStateWrites t writes) final := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, VarintLength.X86_64.StateEq.refl _⟩
  | cons w rest ih =>
    obtain ⟨t', replay, eq⟩ := run.patch w.2 (safe w List.mem_cons_self)
      (peer := {s with mem := s.mem.write w.1 w.2}) ⟨rfl, fun _ => rfl⟩
    obtain ⟨final, scheduled, same⟩ := ih replay (fun w h => safe w (List.mem_cons_of_mem _ h))
    have ordered : StateEq {t with mem := t.mem.write w.1 w.2} t' := eq
    exact ⟨final, scheduled, VarintLength.X86_64.StateEq.trans
      (VarintLength.X86_64.StateEq.writes ordered rest) same⟩

theorem Observed.schedule {base : Val} {s t : Cpu} {trace} (run : Observed base trace s t)
    (slots : List Writes) (count : slots.length = trace.length + 1)
    (safe : ∀ w ∈ slots.flatten, Safe base trace w.1) :
    ∃ final, Interleaves base trace slots s final ∧ StateEq (applyStateWrites t slots.flatten) final := by
  induction trace generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at count
    | cons one rest =>
      cases rest with
      | nil =>
        exact ⟨applyStateWrites s one, .done _ _, by
          simpa using VarintLength.X86_64.StateEq.refl (applyStateWrites s one)⟩
      | cons _ _ => simp at count
  | cons event trail ih =>
    cases slots with
    | nil => simp at count
    | cons peer rest =>
      obtain ⟨peerFinal, replay, agrees⟩ := run.patches peer (fun w h => safe w (by simp [h]))
      cases replay with
      | next head tail =>
        have count' : rest.length = trail.length + 1 := by simp at count; omega
        have allowed (w) (h : w ∈ rest.flatten) : Safe base trail w.1 := by
          obtain ⟨code, data⟩ := safe w (by simp [h])
          exact ⟨code, fun e he => data e (List.mem_cons_of_mem _ he)⟩
        obtain ⟨result, schedule, same⟩ := ih tail rest count' allowed
        refine ⟨result, .next peer head schedule, ?_⟩
        simpa only [List.flatten_cons, applyStateWrites_append] using
          VarintLength.X86_64.StateEq.trans (VarintLength.X86_64.StateEq.writes agrees rest.flatten) same

theorem Run.first_return {base stop : Val} {s t : Cpu} {sites} (run : Run base sites s t)
    (outside : ∀ i : Fin 23, sitePC base i ≠ stop) (returned : t.rip = stop) :
    FirstReturn base stop sites s t := by
  induction run with
  | refl => exact .done returned
  | @next i start mid final trail head _ ih =>
    cases head with
    | exec pc running fetched =>
      exact .next (pc ▸ outside i) (.exec pc running fetched) (ih returned)

theorem Run.start_running {base : Val} {s t : Cpu} {sites} (run : Run base sites s t)
    (running : t.ms = none) : s.ms = none := by
  cases run with
  | refl => exact running
  | next head _ =>
    cases head with
    | exec _ running _ => exact running

set_option linter.unusedSimpArgs false in
theorem StepAt.frame {base : Val} {s t : Cpu} {i : Fin 23} (one : StepAt base i s t)
    (live : t.ms = none) : ambient t = ambient s ∧ preserved t.regs = preserved s.regs ∧
      accessRegs t.regs = advanceStack (accessRegs s.regs) i := by
  cases one with
  | exec pc running fetched =>
    clear pc fetched
    rcases fin_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (step ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩ s).ms = none at live
      change ambient (step ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩ s) = ambient s ∧
        preserved (step ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩ s).regs = advanceStack (accessRegs s.regs) 0
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩ s).ms = none at live
      change ambient (step ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩ s) = ambient s ∧
        preserved (step ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.mov .q (.reg .r9) (.mem { base := some .rsi }), 3⟩ s).regs = advanceStack (accessRegs s.regs) 1
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.shift .shl .q (.reg .r8) (.imm8 3), 4⟩ s).ms = none at live
      change ambient (step ⟨.shift .shl .q (.reg .r8) (.imm8 3), 4⟩ s) = ambient s ∧
        preserved (step ⟨.shift .shl .q (.reg .r8) (.imm8 3), 4⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.shift .shl .q (.reg .r8) (.imm8 3), 4⟩ s).regs = advanceStack (accessRegs s.regs) 2
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.bin .or .q (.reg .r8) (.imm 2), 4⟩ s).ms = none at live
      change ambient (step ⟨.bin .or .q (.reg .r8) (.imm 2), 4⟩ s) = ambient s ∧
        preserved (step ⟨.bin .or .q (.reg .r8) (.imm 2), 4⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.bin .or .q (.reg .r8) (.imm 2), 4⟩ s).regs = advanceStack (accessRegs s.regs) 3
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s).ms = none at live
      change ambient (step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s) = ambient s ∧
        preserved (step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩ s).regs = advanceStack (accessRegs s.regs) 4
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ s).ms = none at live
      change ambient (step ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ s) = ambient s ∧
        preserved (step ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩ s).regs = advanceStack (accessRegs s.regs) 5
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩ s).ms = none at live
      change ambient (step ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩ s) = ambient s ∧
        preserved (step ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.bin .cmp .q (.reg .r8) (.imm 128), 7⟩ s).regs = advanceStack (accessRegs s.regs) 6
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.jcc .b 9, 2⟩ s).ms = none at live
      change ambient (step ⟨.jcc .b 9, 2⟩ s) = ambient s ∧
        preserved (step ⟨.jcc .b 9, 2⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.jcc .b 9, 2⟩ s).regs = advanceStack (accessRegs s.regs) 7
      by_cases taken : Cc.b.eval s.flags = true <;>
        by_cases valid : canonical (s.rip + 2#64 + 9#64) = true <;>
        simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
          taken, valid, ambient, preserved, accessRegs, advanceStack]
    · change (step ⟨.shift .shr .q (.reg .r8) (.imm8 7), 4⟩ s).ms = none at live
      change ambient (step ⟨.shift .shr .q (.reg .r8) (.imm8 7), 4⟩ s) = ambient s ∧
        preserved (step ⟨.shift .shr .q (.reg .r8) (.imm8 7), 4⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.shift .shr .q (.reg .r8) (.imm8 7), 4⟩ s).regs = advanceStack (accessRegs s.regs) 8
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.un .inc .q (.reg .rcx), 3⟩ s).ms = none at live
      change ambient (step ⟨.un .inc .q (.reg .rcx), 3⟩ s) = ambient s ∧
        preserved (step ⟨.un .inc .q (.reg .rcx), 3⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.un .inc .q (.reg .rcx), 3⟩ s).regs = advanceStack (accessRegs s.regs) 9
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.jmp (.rel (-18)), 2⟩ s).ms = none at live
      change ambient (step ⟨.jmp (.rel (-18)), 2⟩ s) = ambient s ∧
        preserved (step ⟨.jmp (.rel (-18)), 2⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.jmp (.rel (-18)), 2⟩ s).regs = advanceStack (accessRegs s.regs) 10
      by_cases valid : canonical (s.rip + 2#64 + 18446744073709551598#64) = true <;>
        simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
          valid, ambient, preserved, accessRegs, advanceStack]
    · change (step ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ s).ms = none at live
      change ambient (step ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ s) = ambient s ∧
        preserved (step ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ s).regs = advanceStack (accessRegs s.regs) 11
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.jcc .b 9, 2⟩ s).ms = none at live
      change ambient (step ⟨.jcc .b 9, 2⟩ s) = ambient s ∧
        preserved (step ⟨.jcc .b 9, 2⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.jcc .b 9, 2⟩ s).regs = advanceStack (accessRegs s.regs) 12
      by_cases taken : Cc.b.eval s.flags = true <;>
        by_cases valid : canonical (s.rip + 2#64 + 9#64) = true <;>
        simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
          taken, valid, ambient, preserved, accessRegs, advanceStack]
    · change (step ⟨.shift .shr .q (.reg .r10) (.imm8 7), 4⟩ s).ms = none at live
      change ambient (step ⟨.shift .shr .q (.reg .r10) (.imm8 7), 4⟩ s) = ambient s ∧
        preserved (step ⟨.shift .shr .q (.reg .r10) (.imm8 7), 4⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.shift .shr .q (.reg .r10) (.imm8 7), 4⟩ s).regs = advanceStack (accessRegs s.regs) 13
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.un .inc .q (.reg .rcx), 3⟩ s).ms = none at live
      change ambient (step ⟨.un .inc .q (.reg .rcx), 3⟩ s) = ambient s ∧
        preserved (step ⟨.un .inc .q (.reg .rcx), 3⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.un .inc .q (.reg .rcx), 3⟩ s).regs = advanceStack (accessRegs s.regs) 14
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.jmp (.rel (-18)), 2⟩ s).ms = none at live
      change ambient (step ⟨.jmp (.rel (-18)), 2⟩ s) = ambient s ∧
        preserved (step ⟨.jmp (.rel (-18)), 2⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.jmp (.rel (-18)), 2⟩ s).regs = advanceStack (accessRegs s.regs) 15
      by_cases valid : canonical (s.rip + 2#64 + 18446744073709551598#64) = true <;>
        simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
          valid, ambient, preserved, accessRegs, advanceStack]
    · change (step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ s).ms = none at live
      change ambient (step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ s) = ambient s ∧
        preserved (step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩ s).regs = advanceStack (accessRegs s.regs) 16
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.jcc .b 6, 2⟩ s).ms = none at live
      change ambient (step ⟨.jcc .b 6, 2⟩ s) = ambient s ∧
        preserved (step ⟨.jcc .b 6, 2⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.jcc .b 6, 2⟩ s).regs = advanceStack (accessRegs s.regs) 17
      by_cases taken : Cc.b.eval s.flags = true <;>
        by_cases valid : canonical (s.rip + 2#64 + 6#64) = true <;>
        simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRipChecked, Cpu.setRip, Cpu.halt,
          taken, valid, ambient, preserved, accessRegs, advanceStack]
    · change (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ s).ms = none at live
      change ambient (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ s) = ambient s ∧
        preserved (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ s).regs = advanceStack (accessRegs s.regs) 18
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).ms = none at live
      change ambient (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) = ambient s ∧
        preserved (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).regs = advanceStack (accessRegs s.regs) 19
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.ret, 1⟩ s).ms = none at live
      change ambient (step ⟨.ret, 1⟩ s) = ambient s ∧
        preserved (step ⟨.ret, 1⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.ret, 1⟩ s).regs = advanceStack (accessRegs s.regs) 20
      by_cases valid : canonical (s.mem.readSize .q s.regs.rsp) = true
      · have effect := return_effect s running valid
        rw [effect.2.2.1]
        exact ⟨by simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem,
          Regs.get, Regs.set, valid, Value.writeView, ambient], rfl, rfl⟩
      · simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Regs.get, Cpu.halt, valid] at live
    · change (step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ s).ms = none at live
      change ambient (step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ s) = ambient s ∧
        preserved (step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ s).regs = advanceStack (accessRegs s.regs) 21
      simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Cpu.getReg, Cpu.setReg,
        Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Ea.offset, Regs.get,
        Regs.set, Value.writeView, ambient, preserved, accessRegs, advanceStack] at live ⊢
      all_goals split <;> simp_all [Cpu.setRip, Cpu.halt, Cpu.setReg, Regs.set,
        ambient, preserved, accessRegs, Value.writeView]
    · change (step ⟨.ret, 1⟩ s).ms = none at live
      change ambient (step ⟨.ret, 1⟩ s) = ambient s ∧
        preserved (step ⟨.ret, 1⟩ s).regs = preserved s.regs ∧
        accessRegs (step ⟨.ret, 1⟩ s).regs = advanceStack (accessRegs s.regs) 22
      by_cases valid : canonical (s.mem.readSize .q s.regs.rsp) = true
      · have effect := return_effect s running valid
        rw [effect.2.2.1]
        exact ⟨by simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem,
          Regs.get, Regs.set, valid, Value.writeView, ambient], rfl, rfl⟩
      · simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Regs.get, Cpu.halt, valid] at live

theorem Run.frame {base : Val} {s t : Cpu} {sites} (run : Run base sites s t)
    (live : t.ms = none) : ambient t = ambient s ∧ preserved t.regs = preserved s.regs := by
  induction run with
  | refl => exact ⟨rfl, rfl⟩
  | next one rest ih =>
    have h := one.frame (rest.start_running live)
    exact ⟨(ih live).1.trans h.1, (ih live).2.trans h.2.1⟩

theorem Run.observe {base : Val} {s t : Cpu} {sites} (run : Run base sites s t)
    (live : t.ms = none) : Observed base (publicTrace (accessRegs s.regs) sites) s t := by
  induction run with
  | refl => exact .refl _
  | @next i start mid final trail one rest ih =>
    have frame := (one.frame (rest.start_running live)).2.2
    have inScope : access (accessRegs start.regs) i = access start.regs i := by
      simp only [access]
      repeat' split <;> rfl
    simp only [publicTrace, inScope, ← frame]
    exact .next one (ih live)

end Libp2p.PBSize.X86_64
