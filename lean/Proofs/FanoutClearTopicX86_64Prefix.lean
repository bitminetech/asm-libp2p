import Proofs.FanoutClearTopicX86_64Stack

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open QClose.X86_64 (load_word move_register)

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def allocate (s : Cpu) : Cpu := step instructions[4]! (saveR13 s)
def keepState (s : Cpu) : Cpu := step instructions[5]! (allocate s)
def loadTopic (s : Cpu) : Cpu := step instructions[6]! (keepState s)
def loadOffset (s : Cpu) : Cpu := step instructions[7]! (loadTopic s)
def selectTopic (s : Cpu) : Cpu := step instructions[8]! (loadOffset s)
def initializeScan (s : Cpu) : Cpu := step instructions[9]! (selectTopic s)

private theorem fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem allocateEffect (s : Cpu) (live : s.ms = none) :
    let t := step instructions[4]! s
    t.regs = {s.regs with rsp := s.regs.rsp - 24} ∧
    t.mem = s.mem ∧ t.rip = s.rip + 4 ∧ t.ms = none := by
  rw [show instructions[4]! = (⟨.bin .sub .q (.reg .rsp) (.imm 24#64), 4⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    fullMask]

private theorem addressEffect (s : Cpu) (live : s.ms = none) :
    let t := step instructions[8]! s
    t.regs = s.regs.set .rbp (s.regs.rbp + s.regs.rbx) ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  rw [show instructions[8]! = (⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.add, Flags.addResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, fullMask]

private theorem indexEffect (s : Cpu) (live : s.ms = none) :
    let t := step instructions[9]! s
    t.regs = s.regs.set .r12 0 ∧
    t.mem = s.mem ∧ t.rip = s.rip + 3 ∧ t.ms = none := by
  rw [show instructions[9]! = (⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]

theorem savedFrame (s : Cpu) {a : Val} {n : Nat}
    (outside : Disjoint a n (frame s) 72) : Agree (saveR13 s).mem s.mem a n := by
  have word (k : Nat) (fits : k < 9) : Disjoint a n (slot s k) 8 :=
    fun p kept touched => outside p kept (slotFrame s fits touched)
  have sp0 : s.regs.rsp = slot s 8 := (initialSlot s).symm
  have sp1 : (saveRBX s).regs.rsp = slot s 7 := pushStack s s .rbx 1 7 sp0
  have sp2 : (saveRBP s).regs.rsp = slot s 6 := pushStack s (saveRBX s) .rbp 1 6 sp1
  have sp3 : (saveR12 s).regs.rsp = slot s 5 := pushStack s (saveRBP s) .r12 2 5 sp2
  have one : Agree (saveRBX s).mem s.mem a n := by
    change Agree (s.mem.writeSize .q (s.regs.rsp - 8#64) _) s.mem a n
    rw [sp0, nextSlot s 7]
    exact (show Agree s.mem s.mem a n from fun _ _ => rfl).writeWord (word 7 (by decide))
  have two : Agree (saveRBP s).mem s.mem a n := by
    change Agree ((saveRBX s).mem.writeSize .q ((saveRBX s).regs.rsp - 8#64) _) s.mem a n
    rw [sp1, nextSlot s 6]
    exact MplexHeader.X86_64.Memory.Agree.writeWord one (word 6 (by decide))
  have three : Agree (saveR12 s).mem s.mem a n := by
    change Agree ((saveRBP s).mem.writeSize .q ((saveRBP s).regs.rsp - 8#64) _) s.mem a n
    rw [sp2, nextSlot s 5]
    exact MplexHeader.X86_64.Memory.Agree.writeWord two (word 5 (by decide))
  change Agree ((saveR12 s).mem.writeSize .q ((saveR12 s).regs.rsp - 8#64) _) s.mem a n
  rw [sp3, nextSlot s 4]
  exact MplexHeader.X86_64.Memory.Agree.writeWord three (word 4 (by decide))

theorem prefixRetires {base : Val} {s : Cpu} (e : Entry base s) :
    Retires base ((List.range 10).map (access base s 0)) s (initializeScan s) ∧
    (initializeScan s).regs.rsp = slot s 1 ∧ (initializeScan s).rip = site base 10 ∧
    (initializeScan s).ms = none ∧ (initializeScan s).mem = (saveR13 s).mem ∧
    (initializeScan s).regs.rbx = (input s).state ∧
    (initializeScan s).regs.rbp = address (input s).state (input s).topicOffset ∧
    (initializeScan s).regs.r12 = 0 ∧
    (initializeScan s).regs.r13 = BitVec.ofNat 64 (input s).topic := by
  obtain ⟨saved, sp, rip, image⟩ := saveRegisters e
  have a := allocateEffect (saveR13 s) e.running
  have b := move_register (allocate s) a.2.2.2 .rbx .rdi 3
  have c := load_word (keepState s) b.2.2.2 .r13 .rsi 0 3
  have d := load_word (loadTopic s) c.2.2.2 .rbp .rsi 8 4
  have f := addressEffect (loadOffset s) d.2.2.2
  have g := indexEffect (selectTopic s) f.2.2.2
  change (allocate s).regs = _ ∧ (allocate s).mem = _ ∧ (allocate s).rip = _ ∧ (allocate s).ms = _ at a
  change (keepState s).regs = _ ∧ (keepState s).mem = _ ∧ (keepState s).rip = _ ∧ (keepState s).ms = _ at b
  change (loadTopic s).regs = _ ∧ (loadTopic s).mem = _ ∧ (loadTopic s).rip = _ ∧ (loadTopic s).ms = _ at c
  change (loadOffset s).regs = _ ∧ (loadOffset s).mem = _ ∧ (loadOffset s).rip = _ ∧ (loadOffset s).ms = _ at d
  change (selectTopic s).regs = _ ∧ (selectTopic s).mem = _ ∧ (selectTopic s).rip = _ ∧ (selectTopic s).ms = _ at f
  change (initializeScan s).regs = _ ∧ (initializeScan s).mem = _ ∧ (initializeScan s).rip = _ ∧ (initializeScan s).ms = _ at g
  have q1 : (keepState s).regs.rsi = (input s).query := by
    rw [b.1, a.1]
    rfl
  have q2 : (loadTopic s).regs.rsi = (input s).query := by
    rw [c.1]
    exact q1
  have initialQuery := savedFrame s (a := (input s).query) (n := 16)
    (fun p query frame => e.frameQuery p frame query)
  have qword : (keepState s).mem.readSize .q ((input s).query) = s.mem.readSize .q ((input s).query) := by
    rw [b.2.1, a.2.1]
    have word := MplexHeader.X86_64.Memory.Agree.readWord
      (Agree.subspan (offset := 0) (size := 8) initialQuery (by decide))
    simpa only [BitVec.add_zero] using word
  have offsetWord : (loadTopic s).mem.readSize .q (address (input s).query 8) = s.mem.readSize .q (address (input s).query 8) := by
    rw [c.2.1, b.2.1, a.2.1]
    exact MplexHeader.X86_64.Memory.Agree.readWord (Agree.subspan initialQuery (by decide))
  have ipa : (allocate s).rip = site base 5 := by
    rw [a.2.2.1, rip]
    change base + 6#64 + 4#64 = base + 10#64
    rw [BitVec.add_assoc]
    rfl
  have ipb : (keepState s).rip = site base 6 := by
    rw [b.2.2.1, ipa]
    change base + 10#64 + 3#64 = base + 13#64
    rw [BitVec.add_assoc]
    rfl
  have ipc : (loadTopic s).rip = site base 7 := by
    rw [c.2.2.1, ipb]
    change base + 13#64 + 3#64 = base + 16#64
    rw [BitVec.add_assoc]
    rfl
  have ipd : (loadOffset s).rip = site base 8 := by
    rw [d.2.2.1, ipc]
    change base + 16#64 + 4#64 = base + 20#64
    rw [BitVec.add_assoc]
    rfl
  have ipf : (selectTopic s).rip = site base 9 := by
    rw [f.2.2.1, ipd]
    change base + 20#64 + 3#64 = base + 23#64
    rw [BitVec.add_assoc]
    rfl
  have ipg : (initializeScan s).rip = site base 10 := by
    rw [g.2.2.1, ipf]
    change base + 23#64 + 3#64 = base + 26#64
    rw [BitVec.add_assoc]
    rfl
  have mA : HasImage base (allocate s).mem := a.2.1 ▸ image
  have mB : HasImage base (keepState s).mem := b.2.1 ▸ mA
  have mC : HasImage base (loadTopic s).mem := c.2.1 ▸ mB
  have mD : HasImage base (loadOffset s).mem := d.2.1 ▸ mC
  have mF : HasImage base (selectTopic s).mem := f.2.1 ▸ mD
  have s4 : Step base (saveR13 s) (allocate s) (access base s 0 4) := by
    have exec := wrapperStep 4 image e.running rip
    change Step base (saveR13 s) (allocate s) ((saveR13 s).rip, []) at exec
    rw [rip] at exec
    exact exec
  have s5 : Step base (allocate s) (keepState s) (access base s 0 5) := by
    have exec := wrapperStep 5 mA a.2.2.2 ipa
    change Step base (allocate s) (keepState s) ((allocate s).rip, []) at exec
    rw [ipa] at exec
    exact exec
  have s6 : Step base (keepState s) (loadTopic s) (access base s 0 6) := by
    have exec := wrapperStep 6 mB b.2.2.2 ipb
    have obs : observation (keepState s) instructions[6]! = access base s 0 6 := by
      change ((keepState s).rip, [(false, (Ea.addr {base := some .rsi} (keepState s) _), 8)]) = _
      simp [access, accessData, ipb, Ea.addr, Ea.offset, Regs.get, q1]
    change Step base (keepState s) (loadTopic s) (observation (keepState s) instructions[6]!) at exec
    rwa [obs] at exec
  have s7 : Step base (loadTopic s) (loadOffset s) (access base s 0 7) := by
    have exec := wrapperStep 7 mC c.2.2.2 ipc
    have obs : observation (loadTopic s) instructions[7]! = access base s 0 7 := by
      change ((loadTopic s).rip, [(false, (Ea.addr {base := some .rsi, disp := 8} (loadTopic s) _), 8)]) = _
      simp [access, accessData, ipc, Ea.addr, Ea.offset, Regs.get, q2, address]
    change Step base (loadTopic s) (loadOffset s) (observation (loadTopic s) instructions[7]!) at exec
    rwa [obs] at exec
  have s8 : Step base (loadOffset s) (selectTopic s) (access base s 0 8) := by
    have exec := wrapperStep 8 mD d.2.2.2 ipd
    change Step base (loadOffset s) (selectTopic s) ((loadOffset s).rip, []) at exec
    rw [ipd] at exec
    exact exec
  have s9 : Step base (selectTopic s) (initializeScan s) (access base s 0 9) := by
    have exec := wrapperStep 9 mF f.2.2.2 ipf
    change Step base (selectTopic s) (initializeScan s) ((selectTopic s).rip, []) at exec
    rw [ipf] at exec
    exact exec
  have tail := Retires.next s4 (.next s5 (.next s6 (.next s7 (.next s8 (.next s9 (.done _))))))
  have m : (initializeScan s).mem = (saveR13 s).mem :=
    g.2.1.trans (f.2.1.trans (d.2.1.trans (c.2.1.trans (b.2.1.trans a.2.1))))
  have regs := g.1
  refine ⟨saved.append tail, ?_, ipg, g.2.2.2, m, ?_, ?_, ?_, ?_⟩
  · rw [regs, f.1, d.1, c.1, b.1, a.1]
    change (saveR13 s).regs.rsp - 24#64 = slot s 1
    rw [sp]
    change s.regs.rsp - 64#64 + 32#64 - 24#64 = s.regs.rsp - 64#64 + 8#64
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [regs, f.1, d.1, c.1, b.1, a.1]
    rfl
  · rw [regs, f.1]
    change (loadOffset s).regs.rbp + (loadOffset s).regs.rbx = _
    have p : (loadOffset s).regs.rbp = (loadTopic s).mem.readSize .q ((loadTopic s).regs.rsi + 8#64) := by
      rw [d.1]
      rfl
    have v : (loadOffset s).regs.rbx = s.regs.rdi := by
      rw [d.1, c.1, b.1, a.1]
      rfl
    rw [p, v]
    rw [q2]
    change (loadTopic s).mem.readSize .q (address (input s).query 8) + _ = _
    rw [offsetWord, BitVec.add_comm]
    simp only [Input.topicOffset, input, address, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [regs]
    rfl
  · rw [regs, f.1, d.1, c.1]
    change (keepState s).mem.readSize .q ((keepState s).regs.rsi + 0#64) = _
    rw [q1, BitVec.add_zero, qword]
    simp only [Input.topic, input, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Libp2p.FanoutClearTopic.X86_64
