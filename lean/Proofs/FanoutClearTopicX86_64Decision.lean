import Proofs.FanoutClearTopicX86_64Row

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

def tested (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  step instructions[21]! (flagsLoaded base s u n)

def chosen (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  (tested base s u n).setRip (site base (if member ((input s).flags n) then 23 else 28))

private theorem fullWord (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem testMember {base : Val} {s t u : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t u n) (valid : n < (input s).peers) :
    Retires base ([21,22].map (access base s n)) (flagsLoaded base s u n) (chosen base s u n) ∧
      (chosen base s u n).regs = (flagsLoaded base s u n).regs ∧
      (chosen base s u n).mem = u.mem ∧ (chosen base s u n).ms = none := by
  let a := flagsLoaded base s u n
  let b := tested base s u n
  obtain ⟨_, regs, mem, live⟩ := rowRead e h r valid
  have word : a.regs.rcx = (input s).flags n := congrArg Regs.rcx regs
  have pc : a.rip + 7#64 = site base 22 := by
    change base + 71#64 + 7#64 = base + 78#64
    rw [BitVec.add_assoc]
    rfl
  have effect : b =
      (((a.undefBit).2).setFlags (Flags.logic .q ((input s).flags n &&& 4#64) a.undefBit.1 a.flags)).setRip
        (site base 22) := by
    change step ⟨.bin .test .q (.reg .rcx) (.imm 4#64), 7⟩ a = _
    simp [step, Cpu.stopped, Op.lockIllegal, show a.ms = none from live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, fullWord, word, pc]
  have bRegs : b.regs = a.regs := by rw [effect]; rfl
  have bMem : b.mem = u.mem := by rw [effect]; exact mem
  have bRun : b.ms = none := by rw [effect]; exact live
  have bIp : b.rip = site base 22 := by rw [effect]; rfl
  have image : HasImage base u.mem := returnedImage e h r
  have test : Step base a b (access base s n 21) := wrapperStep 21 (mem ▸ image) live rfl
  have cond : Cc.eval .e b.flags = !(member ((input s).flags n)) := by
    rw [effect]
    simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, fullWord, member, fanoutMask, Cc.eval, bne]
  have retain : b.rip + 2#64 = site base 23 := by
    rw [bIp]
    change base + 78#64 + 2#64 = base + 80#64
    rw [BitVec.add_assoc]
    rfl
  have skip : b.rip + 2#64 + 25#64 = site base 28 := by
    rw [retain]
    change base + 80#64 + 25#64 = base + 105#64
    rw [BitVec.add_assoc]
    rfl
  have edge := wrapperStep 22 (bMem ▸ image) bRun bIp
  have pick : step instructions[22]! b = chosen base s u n := by
    change step ⟨.jcc .e 25, 2⟩ b = _
    have canonicalTarget : canonical (site base 28) = true := e.wrapperCanonical 105
    have target : site base 23 + 25#64 = site base 28 := by rw [← retain]; exact skip
    cases isMember : member ((input s).flags n) <;>
      simp [step, Cpu.stopped, Op.lockIllegal, bRun, cond, isMember, retain, skip,
        canonicalTarget, chosen, b, Cpu.setRipChecked, target]
    simp [Cpu.setRip, show (tested base s u n).ms = none from bRun]
  change Step base b (step instructions[22]! b) (b.rip, []) at edge
  rw [pick, bIp] at edge
  exact ⟨.next test (.next edge (.done _)), bRegs, bMem, bRun⟩

end Libp2p.FanoutClearTopic.X86_64
