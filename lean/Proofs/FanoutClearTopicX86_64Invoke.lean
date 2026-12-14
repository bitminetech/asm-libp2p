import Proofs.FanoutClearTopicX86_64Loop

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open QClose.X86_64 (move_register)
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def callPeer (base : Val) (s t : Cpu) (n : Nat) : Cpu :=
  { selected base s t n with
    rip := site base 13
    mem := t.mem.writeSize .q (slot s 1) (BitVec.ofNat 64 n) }

def callTopic (base : Val) (s t : Cpu) (n : Nat) : Cpu :=
  { callPeer base s t n with
    rip := site base 14
    mem := (callPeer base s t n).mem.writeSize .q (slot s 2) (BitVec.ofNat 64 (input s).topic) }

def callArgs (base : Val) (s t : Cpu) (n : Nat) : Cpu :=
  { callTopic base s t n with
    rip := site base 17
    regs := { t.regs with rdi := (input s).state, rsi := slot s 1, rdx := slot s 3 } }

def leafEntry (base : Val) (s t : Cpu) (n : Nat) : Cpu :=
  { callArgs base s t n with
    rip := leaf base
    regs := { (callArgs base s t n).regs with rsp := slot s 0 }
    mem := (callArgs base s t n).mem.writeSize .q (slot s 0) (resume base) }

private theorem ones (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem moveEffect (s : Cpu) (live : s.ms = none) (dst src : GPR) (len : Nat) :
    step ⟨.mov .q (.reg dst) (.reg src), len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, live]

private theorem addSite (base : Val) (i j width : Nat) (ok : offsets[i]! + width = offsets[j]!) :
    site base i + BitVec.ofNat 64 width = site base j := by
  simp only [site, address, BitVec.add_assoc, ← BitVec.ofNat_add, ok]

theorem slotNext (s : Cpu) (i : Nat) : slot s i + 8#64 = slot s (i+1) := by
  rw [slot, slot, address, address, BitVec.add_assoc]
  change frame s + (BitVec.ofNat 64 (8*i) + BitVec.ofNat 64 8) = _
  rw [← BitVec.ofNat_add]
  congr 2

private theorem writeImage {base : Val} {s : Cpu} {m : Mem} (e : Entry base s)
    (loaded : HasImage base m) (i : Nat) (fit : i < 9) (v : Val) :
    HasImage base (m.writeSize .q (slot s i) v) :=
  stackImage ((show Agree m m base 123 from fun _ _ => rfl).writeWord
    (fun p code word => e.frameCode p (slotFrame s fit word) code)) loaded

theorem setupLeaf {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s) (h : Header base s t n)
    (valid : n < (input s).peers) :
    Retires base ([12,13,14,15,16,17].map (access base s n)) (selected base s t n) (leafEntry base s t n) := by
  let a := selected base s t n
  let b := callPeer base s t n
  let c := callTopic base s t n
  let d := step instructions[14]! c
  let f := step instructions[15]! d
  let g := callArgs base s t n
  have pa : a.rip = site base 12 := by simp [a, selected, valid, Cpu.setRip]
  have aa : a.regs = t.regs := rfl
  have liveA : a.ms = none := h.running
  have aMem : a.mem = t.mem := rfl
  have imageA : HasImage base a.mem := by change HasImage base t.mem; exact loopImage e h
  have imageB : HasImage base b.mem := writeImage e imageA 1 (by decide) _
  have imageC : HasImage base c.mem := writeImage e imageB 2 (by decide) _
  have e12 : Step base a b (access base s n 12) := by
    have edge := wrapperStep 12 imageA liveA pa
    have effect : step instructions[12]! a = b := by
      change step ⟨.mov .q (memory .rsp) (.reg .r12), 4⟩ a = _
      simp [step, memory, Cpu.stopped, Op.lockIllegal, liveA, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
        Regs.get, Value.trunc, Size.mask, ones, aa, h.stack, h.peerIndex,
        pa, addSite base 12 13 4 (by decide), aMem, b, callPeer]
      simp only [show ((0 : Int) : Val) = 0#64 from rfl, BitVec.add_zero]
      repeat' apply And.intro
      all_goals first | rfl | exact True.intro | exact h.running.symm
    have obs : observation a instructions[12]! = access base s n 12 := by
      change (a.rip, [(true, Ea.addr {base := some .rsp} a _, 8)]) = _
      simp [Ea.addr, Ea.offset, Regs.get, aa, h.stack, pa, access, accessData]
    change Step base a (step instructions[12]! a) (observation a instructions[12]!) at edge
    rwa [effect, obs] at edge
  have e13 : Step base b c (access base s n 13) := by
    have edge := wrapperStep 13 imageB (show b.ms = none from h.running) rfl
    have effect : step instructions[13]! b = c := by
      change step ⟨.mov .q (memory .rsp 8) (.reg .r13), 5⟩ b = _
      have regs : b.regs = t.regs := rfl
      have disp : ((8 : Int) : Val) = 8#64 := rfl
      simp [step, memory, Cpu.stopped, Op.lockIllegal, show b.ms = none from h.running,
        wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
        Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask,
        ones, regs, h.stack, h.topicIndex, disp, slotNext s 1,
        show b.rip = site base 13 from rfl, addSite base 13 14 5 (by decide), c, callTopic]
      repeat' apply And.intro
      all_goals first | rfl | exact True.intro | exact h.running.symm
    have obs : observation b instructions[13]! = access base s n 13 := by
      change (site base 13, [(true, Ea.addr {base := some .rsp, disp := 8} b _, 8)]) = _
      have regs : b.regs = t.regs := rfl
      simp [Ea.addr, Ea.offset, Regs.get, regs, h.stack, slotNext s 1, access, accessData]
    change Step base b (step instructions[13]! b) (observation b instructions[13]!) at edge
    rwa [effect, obs] at edge
  have de := move_register c (show c.ms = none from h.running) .rdi .rbx 3
  have fe := move_register d (show d.ms = none from de.2.2.2) .rsi .rsp 3
  have dr : d.rip = site base 15 := (show d.rip = c.rip + 3 from de.2.2.1).trans
    (addSite base 14 15 3 (by decide))
  have fr : f.rip = site base 16 := by
    have ep : f.rip = d.rip + 3#64 := fe.2.2.1
    rw [ep, dr, addSite base 15 16 3 (by decide)]
  have dm : d.mem = c.mem := de.2.1
  have fm : f.mem = c.mem := (show f.mem = d.mem from fe.2.1).trans dm
  have e14 : Step base c d (access base s n 14) := wrapperStep 14 imageC h.running rfl
  have e15 : Step base d f (access base s n 15) := by
    have edge := wrapperStep 15 (dm ▸ imageC) (show d.ms = none from de.2.2.2) dr
    change Step base d f (d.rip, []) at edge
    rwa [dr] at edge
  have e16 : Step base f g (access base s n 16) := by
    have edge := wrapperStep 16 (fm ▸ imageC) (show f.ms = none from fe.2.2.2) fr
    have effect : step instructions[16]! f = g := by
      change step ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ f = _
      have df : d.regs = t.regs.set .rdi (input s).state := by
        have e : d.regs = c.regs.set .rdi (c.regs.get .rbx) := de.1
        simpa only [show c.regs = t.regs from rfl, Regs.get, h.state] using e
      have ff : f.regs = (t.regs.set .rdi (input s).state).set .rsi (slot s 1) := by
        have e : f.regs = d.regs.set .rsi (d.regs.get .rsp) := fe.1
        rw [e, df]
        simp [Regs.get, Regs.set, h.stack]
      have sp : f.regs.rsp = slot s 1 := by rw [ff]; exact h.stack
      have args : slot s 1 + 16#64 = slot s 3 := by
        rw [show 16#64 = 8#64 + 8#64 from rfl, ← BitVec.add_assoc, slotNext, slotNext]
      simp [step, memory, Cpu.stopped, Op.lockIllegal, show f.ms = none from fe.2.2.2,
        Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get, Value.writeView, fr,
        addSite base 16 17 5 (by decide), sp, args, ff, fm, g, callArgs, Regs.set, h.stack]
      have moveD : d = {c with regs := c.regs.set .rdi (c.regs.get .rbx), rip := c.rip + 3#64} :=
        moveEffect c h.running .rdi .rbx 3
      have moveF : f = {d with regs := d.regs.set .rsi (d.regs.get .rsp), rip := d.rip + 3#64} :=
        moveEffect d de.2.2.2 .rsi .rsp 3
      rw [moveF, moveD]
      repeat' apply And.intro
      all_goals first | rfl | exact True.intro | exact h.running.symm
    change Step base f (step instructions[16]! f) (f.rip, []) at edge
    rwa [effect, fr] at edge
  have e17 : Step base g (leafEntry base s t n) (access base s n 17) := by
    have tgt : g.rip + 5#64 + (-19132#64) = leaf base := by
      change base + 55#64 + 5#64 + (-19132#64) = base + (-19072#64)
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have next : g.rip + 5#64 = resume base := by
      change base + 55#64 + 5#64 = base + 60#64
      rw [BitVec.add_assoc]
      rfl
    have sp : g.regs.rsp - 8#64 = slot s 0 := by
      change t.regs.rsp - 8#64 = _
      rw [h.stack, nextSlot s 0]
    have target : resume base + 18446744073709532484#64 = leaf base := by rw [← next]; exact tgt
    have gp : g.regs.rsp = slot s 1 := h.stack
    have edge := wrapperStep 17 (show HasImage base g.mem from imageC) h.running rfl
    change Step base g (step instructions[17]! g) (g.rip, [(true, g.regs.rsp - 8#64, 8)]) at edge
    have effect : step instructions[17]! g = leafEntry base s t n := by
      change step ⟨.call (.rel (-19132)), 5⟩ g = _
      simp [step, memory, Cpu.stopped, Op.lockIllegal, show g.ms = none from h.running, Cpu.push,
        Cpu.setReg, Cpu.writeMem, Cpu.setRip, Regs.get, Regs.set, tgt, target, e.leafCanonical, sp,
        next, Value.writeView, Value.trunc, Size.mask, ones, leafEntry]
      simp [target, e.leafCanonical, g, h.running]
      exact h.running.symm
    rwa [effect, sp] at edge
  exact .next e12 (.next e13 (.next e14 (.next e15 (.next e16 (.next e17 (.done _))))))

end Libp2p.FanoutClearTopic.X86_64
