import Proofs.FanoutClearTopicX86_64Iterate
import Proofs.VarintPutX86_64

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Disjoint)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem allBits (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def returnValue (s : Cpu) (width : Nat) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip
    (s.rip + BitVec.ofNat 64 width)

def discardArguments (s : Cpu) : Cpu :=
  ((s.setFlags (Flags.add .q s.regs.rsp 24#64 s.flags)).setReg .q .rsp (s.regs.rsp + 24#64)).setRip
    (s.rip + 4#64)

def popState (s : Cpu) (r : GPR) (width : Nat) : Cpu :=
  ((s.setReg .q .rsp (s.regs.rsp + 8#64)).setReg .q r (s.mem.readSize .q s.regs.rsp)).setRip
    (s.rip + BitVec.ofNat 64 width)

private theorem zeroEffect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = returnValue s 2 := by
  simp [step, returnValue, Cpu.stopped, Op.lockIllegal, live, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, wellFormed2, Operand.isMem, Value.trunc, Size.mask]

private theorem discardEffect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩ s = discardArguments s := by
  simp [step, discardArguments, Cpu.stopped, Op.lockIllegal, live, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Regs.get, wellFormed2, Operand.isMem, Value.trunc, Size.mask, Flags.addResult, allBits]

theorem popEffect (s : Cpu) (live : s.ms = none) (r : GPR) (width : Nat) :
    step ⟨.pop .q (.reg r), width⟩ s = popState s r width := by
  simp [step, popState, Cpu.stopped, Op.lockIllegal, live, Cpu.popValue, Cpu.readMem, Regs.get, Cpu.writeOperand,
    Value.trunc, Size.mask, allBits]

private theorem popStep {base : Val} {s u : Cpu} (i : Fin 37) (r : GPR) (width j : Nat)
    (decoded : instructions[i.val]! = ⟨.pop .q (.reg r), width⟩)
    (image : HasImage base u.mem) (live : u.ms = none) (pc : u.rip = site base i.val)
    (stack : u.regs.rsp = slot s j)
    (event : access base s 0 i.val = (site base i.val, [(false, slot s j, 8)])) :
    Step base u (popState u r width) (access base s 0 i.val) := by
  have run := wrapperStep i image live pc
  rw [decoded, popEffect u live r width] at run
  have observed : observation u ⟨.pop .q (.reg r), width⟩ = access base s 0 i.val := by
    rw [event]
    simp [observation, pc, stack]
  change Step base u (popState u r width) _ at run
  rwa [observed] at run

theorem returnWord {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) {i : Nat} (lo : 4 ≤ i) (hi : i < 9) :
    t.mem.readSize .q (slot s i) = (saveR13 s).mem.readSize .q (slot s i) := by
  have stack : Disjoint (slot s i) 8 (input s).state (input s).bytes :=
    fun a stk state => e.frameState a (slotFrame s hi stk) state
  have frame : Agree (activeMemory base s n) (writeWords (saveR13 s).mem (stateWrites s n)) (slot s i) 8 := by
    unfold activeMemory
    split
    · exact fun _ _ => rfl
    · unfold scratch
      exact ((((show Agree _ _ _ _ from fun _ _ => rfl).writeWord
        (apartSlots i 1 hi (by decide) (by omega))).writeWord
        (apartSlots i 2 hi (by decide) (by omega))).writeWord
        (apartSlots i 0 hi (by decide) (by omega))).writeWord
        (apartSlots i 3 hi (by decide) (by omega))
  exact Agree.readWord (Agree.trans (fun a _ => h.memory a)
    (Agree.trans frame (updatesFrame e.geometry _ h.bound stack)))

theorem savedWords (s : Cpu) :
    (saveR13 s).mem.readSize .q (slot s 4) = s.regs.r13 ∧
    (saveR13 s).mem.readSize .q (slot s 5) = s.regs.r12 ∧
    (saveR13 s).mem.readSize .q (slot s 6) = s.regs.rbp ∧
    (saveR13 s).mem.readSize .q (slot s 7) = s.regs.rbx ∧
    (saveR13 s).mem.readSize .q (slot s 8) = returnPC s := by
  have sp0 := initialSlot s
  have sp1 : (saveRBX s).regs.rsp = slot s 7 := pushStack s s .rbx 1 7 sp0.symm
  have sp2 : (saveRBP s).regs.rsp = slot s 6 := pushStack s (saveRBX s) .rbp 1 6 sp1
  have sp3 : (saveR12 s).regs.rsp = slot s 5 := pushStack s (saveRBP s) .r12 2 5 sp2
  have word : (saveR13 s).mem =
      (((s.mem.writeSize .q (slot s 7) s.regs.rbx).writeSize .q (slot s 6) s.regs.rbp).writeSize .q
        (slot s 5) s.regs.r12).writeSize .q (slot s 4) s.regs.r13 := by
    unfold saveR13
    change (saveR12 s).mem.writeSize .q ((saveR12 s).regs.rsp - 8#64) s.regs.r13 = _
    rw [sp3, nextSlot s 4]
    unfold saveR12
    change ((saveRBP s).mem.writeSize .q ((saveRBP s).regs.rsp - 8#64) s.regs.r12).writeSize .q
      (slot s 4) s.regs.r13 = _
    rw [sp2, nextSlot s 5]
    unfold saveRBP
    change (((saveRBX s).mem.writeSize .q ((saveRBX s).regs.rsp - 8#64) s.regs.rbp).writeSize .q
      (slot s 5) s.regs.r12).writeSize .q (slot s 4) s.regs.r13 = _
    rw [sp1, nextSlot s 6]
    unfold saveRBX
    change (((s.mem.writeSize .q (s.regs.rsp - 8#64) s.regs.rbx).writeSize .q (slot s 6) s.regs.rbp).writeSize .q
      (slot s 5) s.regs.r12).writeSize .q (slot s 4) s.regs.r13 = _
    rw [← nextSlot s 7, sp0]
  rw [word]
  refine ⟨readSize_writeSize_q _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [readWord_disjoint _ _ _ _ (apartSlots 5 4 (by decide) (by decide) (by decide)), readSize_writeSize_q]
  · rw [readWord_disjoint _ _ _ _ (apartSlots 6 4 (by decide) (by decide) (by decide)),
      readWord_disjoint _ _ _ _ (apartSlots 6 5 (by decide) (by decide) (by decide)), readSize_writeSize_q]
  · rw [readWord_disjoint _ _ _ _ (apartSlots 7 4 (by decide) (by decide) (by decide)),
      readWord_disjoint _ _ _ _ (apartSlots 7 5 (by decide) (by decide) (by decide)),
      readWord_disjoint _ _ _ _ (apartSlots 7 6 (by decide) (by decide) (by decide)), readSize_writeSize_q]
  · rw [readWord_disjoint _ _ _ _ (apartSlots 8 4 (by decide) (by decide) (by decide)),
      readWord_disjoint _ _ _ _ (apartSlots 8 5 (by decide) (by decide) (by decide)),
      readWord_disjoint _ _ _ _ (apartSlots 8 6 (by decide) (by decide) (by decide)),
      readWord_disjoint _ _ _ _ (apartSlots 8 7 (by decide) (by decide) (by decide)), initialSlot]
    rfl

theorem returnFromScan {base : Val} {s t : Cpu} (e : Entry base s)
    (h : Header base s t (input s).peers) :
    ∃ u, Retires base ([10,11,30,31,32,33,34,35,36].map (access base s 0)) t u ∧
      u.rip = returnPC s ∧ u.ms = none ∧ u.regs.rax = 0 ∧
      u.regs.rsp = s.regs.rsp + 8#64 ∧ u.regs.rbx = s.regs.rbx ∧ u.regs.rbp = s.regs.rbp ∧
      u.regs.r12 = s.regs.r12 ∧ u.regs.r13 = s.regs.r13 ∧ u.mem = t.mem := by
  let a := selected base s t (input s).peers
  let b := returnValue a 2
  let c := discardArguments b
  let d := popState c .r13 2
  let f := popState d .r12 2
  let g := popState f .rbp 1
  let j := popState g .rbx 1
  let u := step instructions[36]! j
  have aPc : a.rip = site base 30 := by simp [a, selected, Cpu.setRip]
  have image : HasImage base t.mem := loopImage e h
  have sa : a.regs.rsp = slot s 1 := h.stack
  have sb : b.regs.rsp = slot s 1 := sa
  have bPc : b.rip = site base 31 := by
    change a.rip + 2#64 = site base 31
    rw [aPc]
    change base + 110#64 + 2#64 = base + 112#64
    rw [BitVec.add_assoc]
    rfl
  have cPc : c.rip = site base 32 := by
    change b.rip + 4#64 = site base 32
    rw [bPc]
    change base + 112#64 + 4#64 = base + 116#64
    rw [BitVec.add_assoc]
    rfl
  have sc : c.regs.rsp = slot s 4 := by
    change b.regs.rsp + 24#64 = _
    rw [sb]
    unfold slot address
    rw [BitVec.add_assoc]
    rfl
  have sd : d.regs.rsp = slot s 5 := by
    change c.regs.rsp + 8#64 = _
    rw [sc, slotNext]
  have sf : f.regs.rsp = slot s 6 := by
    change d.regs.rsp + 8#64 = _
    rw [sd, slotNext]
  have sg : g.regs.rsp = slot s 7 := by
    change f.regs.rsp + 8#64 = _
    rw [sf, slotNext]
  have sj : j.regs.rsp = slot s 8 := by
    change g.regs.rsp + 8#64 = _
    rw [sg, slotNext]
  have dPc : d.rip = site base 33 := by
    change c.rip + 2#64 = _
    rw [cPc]
    change base + 116#64 + 2#64 = base + 118#64
    rw [BitVec.add_assoc]
    rfl
  have fPc : f.rip = site base 34 := by
    change d.rip + 2#64 = _
    rw [dPc]
    change base + 118#64 + 2#64 = base + 120#64
    rw [BitVec.add_assoc]
    rfl
  have gPc : g.rip = site base 35 := by
    change f.rip + 1#64 = _
    rw [fPc]
    change base + 120#64 + 1#64 = base + 121#64
    rw [BitVec.add_assoc]
    rfl
  have jPc : j.rip = site base 36 := by
    change g.rip + 1#64 = _
    rw [gPc]
    change base + 121#64 + 1#64 = base + 122#64
    rw [BitVec.add_assoc]
    rfl
  have e10 : Step base t (compared base s t (input s).peers) (access base s 0 10) :=
    compareCount e h
  have e11 : Step base (compared base s t (input s).peers) a (access base s 0 11) :=
    branchByCount e h
  have e30 : Step base a b (access base s 0 30) := by
    have run := wrapperStep (s := a) 30 image h.running aPc
    change Step base a (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ a) (a.rip, []) at run
    rw [zeroEffect a h.running] at run
    change Step base a b (a.rip, []) at run
    rwa [aPc] at run
  have e31 : Step base b c (access base s 0 31) := by
    have run := wrapperStep (s := b) 31 image h.running bPc
    change Step base b (step ⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩ b) (b.rip, []) at run
    rw [discardEffect b h.running] at run
    change Step base b c (b.rip, []) at run
    rwa [bPc] at run
  have e32 : Step base c d (access base s 0 32) :=
    popStep 32 .r13 2 4 rfl image h.running cPc sc rfl
  have e33 : Step base d f (access base s 0 33) :=
    popStep 33 .r12 2 5 rfl image h.running dPc sd rfl
  have e34 : Step base f g (access base s 0 34) :=
    popStep 34 .rbp 1 6 rfl image h.running fPc sf rfl
  have e35 : Step base g j (access base s 0 35) :=
    popStep 35 .rbx 1 7 rfl image h.running gPc sg rfl
  obtain ⟨w4,w5,w6,w7,w8⟩ := savedWords s
  have retWord : j.mem.readSize .q j.regs.rsp = returnPC s := by
    rw [sj]
    exact (returnWord e h (by decide) (by decide)).trans w8
  have e36 : Step base j u (access base s 0 36) := by
    have run := wrapperStep (s := j) 36 image h.running jPc
    change Step base j u (j.rip, [(false,j.regs.rsp,8)]) at run
    rwa [jPc, sj] at run
  have effect := VarintPut.X86_64.return_effect j h.running (retWord.symm ▸ e.returnCanonical)
  have run : Retires base ([10,11,30,31,32,33,34,35,36].map (access base s 0)) t u :=
    .next e10 (.next e11 (.next e30 (.next e31 (.next e32 (.next e33
      (.next e34 (.next e35 (.next e36 (.done _)))))))))
  refine ⟨u, run, effect.1.trans retWord,
    effect.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, effect.2.1⟩
  · rw [show u.regs = j.regs.set .rsp (j.regs.rsp + 8#64) from effect.2.2.1]
    rfl
  · rw [show u.regs = j.regs.set .rsp (j.regs.rsp + 8#64) from effect.2.2.1]
    change j.regs.rsp + 8#64 = _
    rw [sj, initialSlot]
  · rw [show u.regs = j.regs.set .rsp (j.regs.rsp + 8#64) from effect.2.2.1]
    change t.mem.readSize .q g.regs.rsp = _
    rw [sg]
    exact (returnWord e h (by decide) (by decide)).trans w7
  · rw [show u.regs = j.regs.set .rsp (j.regs.rsp + 8#64) from effect.2.2.1]
    change t.mem.readSize .q f.regs.rsp = _
    rw [sf]
    exact (returnWord e h (by decide) (by decide)).trans w6
  · rw [show u.regs = j.regs.set .rsp (j.regs.rsp + 8#64) from effect.2.2.1]
    change t.mem.readSize .q d.regs.rsp = _
    rw [sd]
    exact (returnWord e h (by decide) (by decide)).trans w5
  · rw [show u.regs = j.regs.set .rsp (j.regs.rsp + 8#64) from effect.2.2.1]
    change t.mem.readSize .q c.regs.rsp = _
    rw [sc]
    exact (returnWord e h (by decide) (by decide)).trans w4

end Libp2p.FanoutClearTopic.X86_64
