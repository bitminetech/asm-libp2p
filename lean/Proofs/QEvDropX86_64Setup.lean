import Requirements.QEvDropX86_64Equal
import Proofs.QCloseX86_64Steps

namespace Libp2p.QEvDrop.X86_64

open X86
open Copy.X86_64 (quiet)
open VarintPut.X86_64 (Observation)

set_option linter.unusedSimpArgs false

theorem wrapper_step {base : Val} {s t : Cpu} {event : Observation} (i : Fin 26)
    (image : HasImage base s.mem) (live : s.ms = none) (pc : s.rip = site base i.val)
    (effect : step instructions[i.val]! s = t) (observe : observed s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  exact .caller i live pc (fetch_site base s i image pc)

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem subtract (s : Cpu) (live : s.ms = none) :
    let t := step instructions[0]! s
    t.regs = {s.regs with rsp := s.regs.rsp - 72} ∧ t.mem = s.mem ∧
      t.rip = s.rip + 4 ∧ t.ms = none := by
  rw [show instructions[0]! = (⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, and_full]

private theorem clear_counter (s : Cpu) (live : s.ms = none) :
    let t := step instructions[3]! s
    t.regs = {s.regs with rcx := 0} ∧ t.mem = s.mem ∧ t.rip = s.rip + 2 ∧ t.ms = none := by
  rw [show instructions[3]! = (⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.logic, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]

theorem setup_exec {base s records accepted} (e : Entry base s records accepted) :
    ∃ t, Retires base (setupTrace base s) s t ∧
      t.rip = site base 4 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = { s.regs with
        rsp := s.regs.rsp - 72
        rsi := BitVec.ofNat 64 accepted
        rdx := BitVec.ofNat 64 (byteCount records)
        rcx := 0 } := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  let t := step instructions[3]! c
  obtain ⟨rA, mA, pcA, okA⟩ := subtract s e.running
  have posS : s.rip = site base 0 := by
    rw [e.pc]
    change base = base + 0#64
    exact (BitVec.add_zero base).symm
  have posA : a.rip = site base 1 := by
    change a.rip = _ at pcA
    rw [pcA, e.pc]
    rfl
  have regsA : a.regs = {s.regs with rsp := s.regs.rsp - 72} := rA
  have mA' : a.mem = s.mem := mA
  obtain ⟨rB, mB, pcB, okB⟩ := QClose.X86_64.load_word a okA .rsi .rsi 0 3
  change b.regs = _ at rB
  change b.mem = _ at mB
  change b.rip = _ at pcB
  have posB : b.rip = site base 2 := by
    rw [pcB, posA]
    simp [site, BitVec.add_assoc]
    rfl
  obtain ⟨rC, mC, pcC, okC⟩ := QClose.X86_64.load_word b okB .rdx .rdi 16 4
  change c.regs = _ at rC
  change c.mem = _ at mC
  change c.rip = _ at pcC
  have posC : c.rip = site base 3 := by
    rw [pcC, posB]
    simp [site, BitVec.add_assoc]
    rfl
  obtain ⟨rT, mT, pcT, okT⟩ := clear_counter c okC
  change t.regs = _ at rT
  change t.mem = _ at mT
  change t.rip = _ at pcT
  have posT : t.rip = site base 4 := by
    rw [pcT, posC]
    simp [site, BitVec.add_assoc]
    rfl
  have imageA : HasImage base a.mem := mA'.symm ▸ e.wrapper
  have imageB : HasImage base b.mem := mB.symm ▸ imageA
  have imageC : HasImage base c.mem := mC.symm ▸ imageB
  have s0 : Step base s a (event base 0 quiet) := by
    apply wrapper_step 0 e.wrapper e.running posS rfl
    change (⟨s.rip, 4, none, none⟩ : Observation) = _
    rw [posS]
    rfl
  have s1 : Step base a b (event base 1 (some (inputAddress s, 8), none)) := by
    apply wrapper_step 1 imageA okA posA rfl
    change (⟨a.rip, 3, some (({base := some .rsi} : Ea).addr a (a.rip + 3), 8), none⟩ : Observation) = _
    rw [posA]
    simp [event, instructions, sites, Ea.addr, Ea.offset, Regs.get, regsA, inputAddress]
  have s2 : Step base b c (event base 2 (some (countAddress s, 8), none)) := by
    apply wrapper_step 2 imageB okB posB rfl
    change (⟨b.rip, 4, some (({base := some .rdi, disp := 16} : Ea).addr b (b.rip + 4), 8), none⟩ : Observation) = _
    rw [posB]
    simp [event, instructions, sites, Ea.addr, Ea.offset, Regs.get, rB, regsA, Regs.set, countAddress, stateAddress]
  have s3 : Step base c t (event base 3 quiet) := by
    apply wrapper_step 3 imageC okC posC rfl
    change (⟨c.rip, 2, none, none⟩ : Observation) = _
    rw [posC]
    rfl
  refine ⟨t, .next s0 (.next s1 (.next s2 (.next s3 .done))), posT, okT,
    mT.trans (mC.trans (mB.trans mA')), ?_⟩
  rw [rT, rC, rB, regsA, mB, mA']
  have inWord := e.inputValue
  have countWord := e.countValue
  unfold inputAddress at inWord
  unfold countAddress stateAddress at countWord
  simp [Regs.set, Regs.get, inWord]
  exact countWord

end Libp2p.QEvDrop.X86_64
