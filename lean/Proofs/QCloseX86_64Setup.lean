import Proofs.QCloseX86_64Steps

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open MplexHeader.X86_64 (spill call_effect)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def afterSetup (s : Cpu) : Cpu :=
  (List.range 9).foldl (fun st i => step instructions[i]! st) s

theorem setup_effect {base : Addr} {s : Cpu} {q : Input} (entry : Entry base s q) :
    let t := afterSetup s
    Retires base (setupTrace base s) s t ∧
    t.rip = callee base ∧ t.ms = none ∧ t.regs.rdi = s.regs.rdi ∧
    t.regs.rsi = slot s 1 ∧ t.regs.rdx = slot s 3 ∧ t.regs.rsp = privateStack s ∧
    t.mem = stackWrites base s q s.mem := by
  generalize run0 : step instructions[0]! s = a
  have e0 : a.regs = {s.regs with rsp := frame s} ∧ a.mem = s.mem ∧ a.rip = s.rip + 4 ∧ a.ms = none := by
    rw [← run0]
    exact subtract s entry.running
  generalize run1 : step instructions[1]! a = b
  have e1 : b.regs = a.regs.set .rcx q.connection ∧ b.mem = a.mem ∧ b.rip = a.rip + 3 ∧ b.ms = none := by
    rw [← run1]
    simpa [e0.1, e0.2.1, Regs.get, entry.inputWord] using load_word a e0.2.2.2 .rcx .rsi 0 3
  generalize run2 : step instructions[2]! b = c
  have e2 : c.mem = b.mem.writeSize .q (slot s 4) s.regs.rdi ∧ c.regs = b.regs ∧ c.rip = b.rip + 5 ∧ c.ms = none := by
    rw [← run2]
    simpa [e1.1, e0.1, Regs.set, Regs.get, ← frame_offset s 24, slot] using spill b e1.2.2.2 .rdi 24 5
  generalize run3 : step instructions[3]! c = d
  have e3 : d.mem = c.mem.writeSize .q (slot s 5) q.connection ∧ d.regs = c.regs ∧ d.rip = c.rip + 5 ∧ d.ms = none := by
    rw [← run3]
    simpa [e2.2.1, e1.1, e0.1, Regs.set, Regs.get, ← frame_offset s 32, slot] using spill c e2.2.2.2 .rcx 32 5
  generalize run4 : step instructions[4]! d = e
  have e4 : e.mem = d.mem.writeSize .q (slot s 1) kind ∧ e.regs = d.regs ∧ e.rip = d.rip + 8 ∧ e.ms = none := by
    rw [← run4]
    simpa [e3.2.1, e2.2.1, e1.1, e0.1, Regs.set, Regs.get, slot, ← frame_offset s 0, kind] using spill_immediate d e3.2.2.2 0 7 8
  generalize run5 : step instructions[5]! e = f
  have e5 : f.mem = e.mem.writeSize .q (slot s 2) (BitVec.ofNat 64 size) ∧ f.regs = e.regs ∧ f.rip = e.rip + 9 ∧ f.ms = none := by
    rw [← run5]
    simpa [e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set, Regs.get, slot, ← frame_offset s 8, size] using spill_immediate e e4.2.2.2 8 32 9
  generalize run6 : step instructions[6]! f = g
  have e6 : g.regs = f.regs.set .rsi (slot s 1) ∧ g.mem = f.mem ∧ g.rip = f.rip + 3 ∧ g.ms = none := by
    rw [← run6]
    simpa [e5.2.1, e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set, Regs.get, slot, ← frame_offset s 0] using move_register f e5.2.2.2 .rsi .rsp 3
  generalize run7 : step instructions[7]! g = h
  have e7 : h.regs = g.regs.set .rdx (slot s 3) ∧ h.mem = g.mem ∧ h.rip = g.rip + 5 ∧ h.ms = none := by
    rw [← run7]
    simpa [e6.1, e5.2.1, e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set, Regs.get, slot, ← frame_offset s 16] using effective_address g e6.2.2.2

  have targetRip : h.rip + 5#64 = resume base := by
    simp only [e7.2.2.1, e6.2.2.1, e5.2.2.1, e4.2.2.1, e3.2.2.1, e2.2.2.1,
      e1.2.2.1, e0.2.2.1, entry.pc, resume, BitVec.add_assoc]
    rfl
  have stackBeforeCall : h.regs.rsp - 8#64 = privateStack s := by
    simp only [e7.1, e6.1, e5.2.1, e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set,
      frame, privateStack, BitVec.sub_sub]
    rfl
  have target : canonical (h.rip + 5#64 + (-127#64)) = true :=
    (congrArg (fun x => canonical (x + (-127#64))) targetRip).trans
      ((congrArg canonical (call_target base)).trans entry.calleeCanonical)
  generalize run8 : step instructions[8]! h = t
  have e8 : t.rip = callee base ∧ t.regs = {h.regs with rsp := privateStack s} ∧ t.mem = h.mem.writeSize .q (privateStack s) (resume base) ∧ t.ms = none := by
    rw [← run8]
    have eff := call_effect h e7.2.2.2 (-127#64) target
    change (step instructions[8]! h).rip = _ ∧ _ ∧ _ ∧ _
    exact ⟨(eff.1.trans (congrArg (· + (-127#64)) targetRip)).trans (call_target base),
      eff.2.1.trans (congrArg (fun rsp => {h.regs with rsp := rsp}) stackBeforeCall),
      (eff.2.2.1.trans (by rw [stackBeforeCall, targetRip])),
      eff.2.2.2⟩

  have actual : afterSetup s = t := by
    unfold afterSetup
    change step instructions[8]! (step instructions[7]! (step instructions[6]!
      (step instructions[5]! (step instructions[4]! (step instructions[3]!
        (step instructions[2]! (step instructions[1]! (step instructions[0]! s)))))))) = t
    rw [run0, run1, run2, run3, run4, run5, run6, run7, run8]
  rw [actual]
  have ok : ∀ (i : Nat), 8 * i + 8 ≤ 56 →
      Disjoint base image.length (slot s i) 8 := by
    intro i fits a code word
    exact entry.wrapperFrame a code (slot_frame s i fits word)
  have mem0 : Agree a.mem s.mem base image.length := by rw [e0.2.1]; exact fun _ _ => rfl
  have mem1 : Agree b.mem s.mem base image.length := by rwa [e1.2.1]
  have mem2 : Agree c.mem s.mem base image.length := by
    rw [e2.1]; exact mem1.writeWord (ok 4 (by decide))
  have mem3 : Agree d.mem s.mem base image.length := by
    rw [e3.1]; exact mem2.writeWord (ok 5 (by decide))
  have mem4 : Agree e.mem s.mem base image.length := by
    rw [e4.1]; exact mem3.writeWord (ok 1 (by decide))
  have mem5 : Agree f.mem s.mem base image.length := by
    rw [e5.1]; exact mem4.writeWord (ok 2 (by decide))
  have mem6 : Agree g.mem s.mem base image.length := by rwa [e6.2.1]
  have mem7 : Agree h.mem s.mem base image.length := by rwa [e7.2.1]
  refine ⟨?_, e8.1, e8.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · change Retires base [_, _, _, _, _, _, _, _, _] s t
    have p0 : s.rip = site base 0 := by
      rw [entry.pc]
      change base = base + 0#64
      rw [BitVec.add_zero]
    have l0 : Step base s a (site base 0, []) := by
      apply atSite ⟨0, by decide⟩ entry.wrapper entry.running p0 run0
      change (s.rip, ([] : List QEvent.X86_64.Access)) = _
      rw [p0]
    have p1 : a.rip = site base 1 := by
      simp only [e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l1 : Step base a b (site base 1, [(false, s.regs.rsi, 8)]) := by
      apply atSite ⟨1, by decide⟩ (image_agree mem0 entry.wrapper) e0.2.2.2 p1 run1
      simp only [show instructions[(⟨1, by decide⟩ : Fin 17).val]! = instructions[1]! from rfl,
        show instructions[1]! = (⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ : Instr) from rfl,
        observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        BitVec.add_zero, BitVec.zero_add, p1]
      simp [e0.1]
    have p2 : b.rip = site base 2 := by
      simp only [e1.2.2.1, e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l2 : Step base b c (site base 2, [(true, slot s 4, 8)]) := by
      apply atSite ⟨2, by decide⟩ (image_agree mem1 entry.wrapper) e1.2.2.2 p2 run2
      simp only [show instructions[(⟨2, by decide⟩ : Fin 17).val]! = instructions[2]! from rfl,
        show instructions[2]! = (⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdi), 5⟩ : Instr) from rfl,
        observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        BitVec.add_zero, BitVec.zero_add, p2]
      simp only [e1.1, e0.1, Regs.set, Bool.false_eq_true, if_false, List.nil_append, BitVec.add_zero, slot, ← frame_offset s 24]
      change (_, [(true, frame s + 0#64 + 24#64, 8)]) = (_, [(true, frame s + 24#64, 8)])
      simp
    have p3 : c.rip = site base 3 := by
      simp only [e2.2.2.1, e1.2.2.1, e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l3 : Step base c d (site base 3, [(true, slot s 5, 8)]) := by
      apply atSite ⟨3, by decide⟩ (image_agree mem2 entry.wrapper) e2.2.2.2 p3 run3
      simp only [show instructions[(⟨3, by decide⟩ : Fin 17).val]! = instructions[3]! from rfl,
        show instructions[3]! = (⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rcx), 5⟩ : Instr) from rfl,
        observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        BitVec.add_zero, BitVec.zero_add, p3]
      simp only [e2.2.1, e1.1, e0.1, Regs.set, Bool.false_eq_true, if_false, List.nil_append, BitVec.add_zero, slot, ← frame_offset s 32]
      change (_, [(true, frame s + 0#64 + 32#64, 8)]) = (_, [(true, frame s + 32#64, 8)])
      simp
    have p4 : d.rip = site base 4 := by
      simp only [e3.2.2.1, e2.2.2.1, e1.2.2.1, e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l4 : Step base d e (site base 4, [(true, slot s 1, 8)]) := by
      apply atSite ⟨4, by decide⟩ (image_agree mem3 entry.wrapper) e3.2.2.2 p4 run4
      simp only [show instructions[(⟨4, by decide⟩ : Fin 17).val]! = instructions[4]! from rfl,
        show instructions[4]! = (⟨.mov .q (.mem {base := some .rsp}) (.imm 7), 8⟩ : Instr) from rfl,
        observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        BitVec.add_zero, BitVec.zero_add, p4]
      simp only [e3.2.1, e2.2.1, e1.1, e0.1, Regs.set, Bool.false_eq_true, if_false, List.nil_append, BitVec.add_zero, slot, ← frame_offset s 0]
      change (_, [(true, frame s + 0#64 + 0#64, 8)]) = (_, [(true, frame s, 8)])
      simp
    have p5 : e.rip = site base 5 := by
      simp only [e4.2.2.1, e3.2.2.1, e2.2.2.1, e1.2.2.1, e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l5 : Step base e f (site base 5, [(true, slot s 2, 8)]) := by
      apply atSite ⟨5, by decide⟩ (image_agree mem4 entry.wrapper) e4.2.2.2 p5 run5
      simp only [show instructions[(⟨5, by decide⟩ : Fin 17).val]! = instructions[5]! from rfl,
        show instructions[5]! = (⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 32), 9⟩ : Instr) from rfl,
        observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        BitVec.add_zero, BitVec.zero_add, p5]
      simp only [e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set, Bool.false_eq_true, if_false, List.nil_append, BitVec.add_zero, slot, ← frame_offset s 8]
      change (_, [(true, frame s + 0#64 + 8#64, 8)]) = (_, [(true, frame s + 8#64, 8)])
      simp
    have p6 : f.rip = site base 6 := by
      simp only [e5.2.2.1, e4.2.2.1, e3.2.2.1, e2.2.2.1, e1.2.2.1, e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l6 : Step base f g (site base 6, []) := by
      apply atSite ⟨6, by decide⟩ (image_agree mem5 entry.wrapper) e5.2.2.2 p6 run6
      change (f.rip, ([] : List QEvent.X86_64.Access)) = _
      rw [p6]
    have p7 : g.rip = site base 7 := by
      simp only [e6.2.2.1, e5.2.2.1, e4.2.2.1, e3.2.2.1, e2.2.2.1, e1.2.2.1, e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l7 : Step base g h (site base 7, []) := by
      apply atSite ⟨7, by decide⟩ (image_agree mem6 entry.wrapper) e6.2.2.2 p7 run7
      change (g.rip, ([] : List QEvent.X86_64.Access)) = _
      rw [p7]
    have p8 : h.rip = site base 8 := by
      simp only [e7.2.2.1, e6.2.2.1, e5.2.2.1, e4.2.2.1, e3.2.2.1, e2.2.2.1, e1.2.2.1, e0.2.2.1, entry.pc, site, BitVec.add_assoc]
      rfl
    have l8 : Step base h t (site base 8, [(true, privateStack s, 8)]) := by
      apply atSite ⟨8, by decide⟩ (image_agree mem7 entry.wrapper) e7.2.2.2 p8 run8
      change (h.rip, [(true, h.regs.rsp - 8#64, 8)]) = _
      rw [p8]
      rw [stackBeforeCall]
    exact .next l0 (.next l1 (.next l2 (.next l3 (.next l4 (.next l5 (.next l6 (.next l7 (.next l8 (.done t)))))))))
  · simp [e8.2.1, e7.1, e6.1, e5.2.1, e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set]
  · simp [e8.2.1, e7.1, e6.1, e5.2.1, e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set]
  · simp [e8.2.1, e7.1, e6.1, e5.2.1, e4.2.1, e3.2.1, e2.2.1, e1.1, e0.1, Regs.set]
  · simp [e8.2.1]
  · rw [e8.2.2.1, e7.2.1, e6.2.1, e5.1, e4.1, e3.1, e2.1, e1.2.1, e0.2.1]
    rfl

end Libp2p.QClose.X86_64
