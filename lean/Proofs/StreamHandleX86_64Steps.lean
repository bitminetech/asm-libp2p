import Requirements.StreamHandleX86_64
import Proofs.MplexHeaderX86_64

namespace Libp2p.StreamHandle.X86_64

open X86
open MplexHeader.X86_64 (spill call_effect add_effect)

variable [placement : Placement]

set_option linter.unusedSimpArgs false in
omit placement in
theorem subtract (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.bin .sub .q (.reg .rsp) (.imm 56#64), 4⟩ s
    a.regs = {s.regs with rsp := s.regs.rsp - 56#64} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    BitVec.and_allOnes]
  have full (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
  rw [full, full]

set_option linter.unusedSimpArgs false in
omit placement in
theorem load_word (s : Cpu) (running : s.ms = none) (base : GPR) (disp : Val) (width : Nat) :
    let a := step ⟨.mov .q (.reg .rax) (.mem {base := some base, disp}), width⟩ s
    a.regs = s.regs.set .rax (s.mem.readSize .q (s.regs.get base + disp)) ∧
      a.mem = s.mem ∧ a.rip = s.rip + BitVec.ofNat 64 width ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.writeView]

set_option linter.unusedSimpArgs false in
omit placement in
theorem scale_word (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.mov .q (.reg .rax) (.imm 0x1d37a6f4e#64), 10⟩ s
    a.regs = s.regs.set .rax 0x1d37a6f4e#64 ∧
      a.mem = s.mem ∧ a.rip = s.rip + 10#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView,
    Value.trunc, Size.mask]

set_option linter.unusedSimpArgs false in
omit placement in
theorem set_descriptor (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ s
    a.regs = s.regs.set .rsi (s.regs.rsp + 32#64) ∧
      a.mem = s.mem ∧ a.rip = s.rip + 5#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

theorem image_agree {base : Val} {m n : Mem}
    (agreement : MplexHeader.X86_64.Memory.Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i inside
  rw [agreement _ ⟨i, List.mem_range.mp inside, rfl⟩]

omit placement in
theorem frame_offset (s : Cpu) (i : Nat) :
    frame s + BitVec.ofNat 64 i = privateStack s + BitVec.ofNat 64 (8 + i) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have baseEq : frame s = privateStack s + 8#64 := by
    unfold frame privateStack
    have inner : s.regs.rsp - 64#64 = s.regs.rsp - 56#64 - 8#64 := by
      rw [BitVec.sub_sub]
      rfl
    rw [inner, BitVec.sub_add_cancel]
  rw [baseEq]

private theorem spill_safe {base : Val} {s : Cpu} (apart : MplexHeader.Disjoint base image.length (privateStack s) 72)
    (i : Nat) (fit : 8 + i + 8 ≤ 72) :
    MplexHeader.Disjoint base image.length (frame s + BitVec.ofNat 64 i) 8 := by
  rw [frame_offset]
  intro a code stack
  exact apart a code (MplexHeader.subspan (offset := 8 + i) fit stack)

theorem atSite {base : Val} {s t : Cpu} {event : Handle.X86_64.Event}
    (i : Fin 11) (loaded : HasImage base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (effect : step instructions[i.val]! s = t) (access : observation s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  exact .caller (.exec i running pc (fetch_site base s i loaded pc))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem setup_effect {base : Val} {s : Cpu} (atBase : s.rip = base) (running : s.ms = none)
    (loaded : HasImage base s.mem)
    (apart : MplexHeader.Disjoint base image.length (privateStack s) 72)
    (target : canonical (leaf base) = true)
    (tableRead : (s.mem.writeSize .q (descriptor s) (s.mem.readSize .q s.regs.rsi)).readSize .q
      (s.regs.rdi + 1312#64) = s.mem.readSize .q (s.regs.rdi + 1312#64)) :
    let t := afterSetup s
    Retires base (setupTrace base s) s t ∧ t.rip = leaf base ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = descriptor s ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rsp = privateStack s ∧
      t.mem = ((((s.mem.writeSize .q (descriptor s) (s.mem.readSize .q s.regs.rsi)).writeSize
        .q (descriptor s + 8#64) (s.mem.readSize .q (s.regs.rdi + 1312#64))).writeSize
        .q (descriptor s + 16#64) 0x1d37a6f4e#64).writeSize
        .q (privateStack s) (base + 49#64)) := by
  generalize state_a : step ⟨.bin .sub .q (.reg .rsp) (.imm 56#64), 4⟩ s = a
  have e0 : a.regs = {s.regs with rsp := frame s} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4#64 ∧ a.ms = none := by
    rw [← state_a]
    exact subtract s running
  generalize state_b : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0#64}), 3⟩ a = b
  have e1 : b.regs = a.regs.set .rax (a.mem.readSize .q (a.regs.rsi + 0#64)) ∧
      b.mem = a.mem ∧ b.rip = a.rip + 3#64 ∧ b.ms = none := by
    rw [← state_b]
    exact load_word a e0.2.2.2 .rsi 0#64 3
  generalize state_c : step ⟨.mov .q (.mem {base := some .rsp, disp := 32#64}) (.reg .rax), 5⟩ b = c
  have e2 : c.mem = b.mem.writeSize .q (b.regs.rsp + 32#64) b.regs.rax ∧
      c.regs = b.regs ∧ c.rip = b.rip + 5#64 ∧ c.ms = none := by
    rw [← state_c]
    exact spill b e1.2.2.2 .rax 32#64 5
  generalize state_d : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1312#64}), 7⟩ c = d
  have e3 : d.regs = c.regs.set .rax (c.mem.readSize .q (c.regs.rdi + 1312#64)) ∧
      d.mem = c.mem ∧ d.rip = c.rip + 7#64 ∧ d.ms = none := by
    rw [← state_d]
    exact load_word c e2.2.2.2 .rdi 1312#64 7
  generalize state_e : step ⟨.mov .q (.mem {base := some .rsp, disp := 40#64}) (.reg .rax), 5⟩ d = e
  have e4 : e.mem = d.mem.writeSize .q (d.regs.rsp + 40#64) d.regs.rax ∧
      e.regs = d.regs ∧ e.rip = d.rip + 5#64 ∧ e.ms = none := by
    rw [← state_e]
    exact spill d e3.2.2.2 .rax 40#64 5
  generalize state_f : step ⟨.mov .q (.reg .rax) (.imm 0x1d37a6f4e#64), 10⟩ e = f
  have e5 : f.regs = e.regs.set .rax 0x1d37a6f4e#64 ∧
      f.mem = e.mem ∧ f.rip = e.rip + 10#64 ∧ f.ms = none := by
    rw [← state_f]
    exact scale_word e e4.2.2.2
  generalize state_g : step ⟨.mov .q (.mem {base := some .rsp, disp := 48#64}) (.reg .rax), 5⟩ f = g
  have e6 : g.mem = f.mem.writeSize .q (f.regs.rsp + 48#64) f.regs.rax ∧
      g.regs = f.regs ∧ g.rip = f.rip + 5#64 ∧ g.ms = none := by
    rw [← state_g]
    exact spill f e5.2.2.2 .rax 48#64 5
  generalize state_h : step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩ g = h
  have e7 : h.regs = g.regs.set .rsi (g.regs.rsp + 32#64) ∧
      h.mem = g.mem ∧ h.rip = g.rip + 5#64 ∧ h.ms = none := by
    rw [← state_h]
    exact set_descriptor g e6.2.2.2
  have returnPC : h.rip + 5#64 = base + 49#64 := by
    rw [e7.2.2.1, e6.2.2.1, e5.2.2.1, e4.2.2.1, e3.2.2.1, e2.2.2.1, e1.2.2.1,
      e0.2.2.1, atBase]
    simp only [BitVec.add_assoc]
    rfl
  have called : h.rip + 5#64 + callDelta = leaf base := by rw [returnPC, call_target]
  have canCall : canonical (h.rip + 5#64 + callDelta) = true := called ▸ target
  have e8 := call_effect h e7.2.2.2 callDelta canCall
  have unfoldSetup : afterSetup s = step ⟨.call (.rel callDelta), 5⟩ h := by
    unfold afterSetup
    change step ⟨.call (.rel callDelta), 5⟩
      (step instructions[7]! (step instructions[6]! (step instructions[5]!
        (step instructions[4]! (step instructions[3]! (step instructions[2]!
          (step instructions[1]! (step instructions[0]! s)))))))) = _
    rw [show step instructions[0]! s = a from state_a,
      show step instructions[1]! a = b from state_b,
      show step instructions[2]! b = c from state_c,
      show step instructions[3]! c = d from state_d,
      show step instructions[4]! d = e from state_e,
      show step instructions[5]! e = f from state_f,
      show step instructions[6]! f = g from state_g,
      show step instructions[7]! g = h from state_h]
  dsimp only
  rw [unfoldSetup]
  have pushed : frame s - 8#64 = privateStack s := by
    unfold frame privateStack
    rw [BitVec.sub_sub]
    rfl
  have second : frame s + 40#64 = descriptor s + 8#64 := by
    unfold descriptor
    rw [BitVec.add_assoc]
    rfl
  have third : frame s + 48#64 = descriptor s + 16#64 := by
    unfold descriptor
    rw [BitVec.add_assoc]
    rfl
  refine ⟨?_, e8.1.trans called, e8.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  all_goals try
    rw [e8.2.1, e7.1, e6.2.1, e5.1, e4.2.1, e3.1, e2.2.1, e1.1, e0.1]
    simp only [Regs.set, descriptor, frame, privateStack, BitVec.sub_sub]
    first | done | (congr 1 <;> decide)
  rw [e8.2.2.1, returnPC, e7.2.1, e6.1, e5.2.1, e4.1, e3.2.1, e2.1, e1.2.1, e0.2.1,
    e7.1, e6.2.1, e5.1, e4.2.1, e3.1, e2.2.1, e1.1, e0.1]
  rw [e2.1, e1.1, e0.1, e1.2.1, e0.2.1]
  simp only [Regs.set, BitVec.add_zero]
  rw [pushed]
  change ((((s.mem.writeSize .q (frame s + 32#64) (s.mem.readSize .q s.regs.rsi)).writeSize
    .q (frame s + 40#64)
    ((s.mem.writeSize .q (frame s + 32#64) (s.mem.readSize .q s.regs.rsi)).readSize .q
      (s.regs.rdi + 1312#64))).writeSize .q (frame s + 48#64) 0x1d37a6f4e#64).writeSize
    .q (privateStack s) (base + 49#64)) = _
  rw [second, third]
  exact congrArg (fun x => (((s.mem.writeSize .q (descriptor s) (s.mem.readSize .q s.regs.rsi)).writeSize
    .q (descriptor s + 8#64) x).writeSize .q (descriptor s + 16#64) 0x1d37a6f4e#64).writeSize
    .q (privateStack s) (base + 49#64)) tableRead

  have imageA : HasImage base a.mem := e0.2.1.symm ▸ loaded
  have imageB : HasImage base b.mem := e1.2.1.symm ▸ imageA
  have preserveWrite {m : Mem} (i : Nat) (fit : 8 + i + 8 ≤ 72) (value : Val)
      (original : HasImage base m) :
      HasImage base (m.writeSize .q (frame s + BitVec.ofNat 64 i) value) :=
    image_agree (MplexHeader.X86_64.Memory.Agree.writeWord (fun _ _ => rfl) (spill_safe apart i fit)) original
  have spA : a.regs.rsp = frame s := congrArg Regs.rsp e0.1
  have spB : b.regs.rsp = frame s := by rw [e1.1]; exact spA
  have spC : c.regs.rsp = frame s := e2.2.1 ▸ spB
  have spD : d.regs.rsp = frame s := by rw [e3.1]; exact spC
  have spE : e.regs.rsp = frame s := e4.2.1 ▸ spD
  have spF : f.regs.rsp = frame s := by rw [e5.1]; exact spE
  have spG : g.regs.rsp = frame s := e6.2.1 ▸ spF
  have spH : h.regs.rsp = frame s := by rw [e7.1]; exact spG
  have imageC : HasImage base c.mem := by
    rw [e2.1, spB]
    exact preserveWrite 32 (by decide) _ imageB
  have imageD : HasImage base d.mem := e3.2.1.symm ▸ imageC
  have imageE : HasImage base e.mem := by
    rw [e4.1, spD]
    exact preserveWrite 40 (by decide) _ imageD
  have imageF : HasImage base f.mem := e5.2.1.symm ▸ imageE
  have imageG : HasImage base g.mem := by
    rw [e6.1, spF]
    exact preserveWrite 48 (by decide) _ imageF
  have imageH : HasImage base h.mem := e7.2.1.symm ▸ imageG
  have pcA : a.rip = base + 4#64 := by rw [e0.2.2.1, atBase]
  have pcB : b.rip = base + 7#64 := by rw [e1.2.2.1, pcA, BitVec.add_assoc]; rfl
  have pcC : c.rip = base + 12#64 := by rw [e2.2.2.1, pcB, BitVec.add_assoc]; rfl
  have pcD : d.rip = base + 19#64 := by rw [e3.2.2.1, pcC, BitVec.add_assoc]; rfl
  have pcE : e.rip = base + 24#64 := by rw [e4.2.2.1, pcD, BitVec.add_assoc]; rfl
  have pcF : f.rip = base + 34#64 := by rw [e5.2.2.1, pcE, BitVec.add_assoc]; rfl
  have pcG : g.rip = base + 39#64 := by rw [e6.2.2.1, pcF, BitVec.add_assoc]; rfl
  have pcH : h.rip = base + 44#64 := by rw [e7.2.2.1, pcG, BitVec.add_assoc]; rfl
  have first : Step base s a (base, []) := by
    refine atSite 0 loaded running ?_ state_a ?_
    · change s.rip = base + 0#64
      simpa only [BitVec.add_zero] using atBase
    · change (s.rip, []) = _
      rw [atBase]
  have secondStep : Step base a b (base + 4#64, [(false, s.regs.rsi, 8)]) := by
    refine atSite 1 imageA e0.2.2.2 pcA state_b ?_
    change observation a ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0#64}), 3⟩ = _
    simp only [observation, Handle.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      List.nil_append, List.append_nil]
    rw [pcA, e0.1]
    simp [BitVec.add_zero, Regs.set]
  have thirdStep : Step base b c (base + 7#64, [(true, descriptor s, 8)]) := by
    refine atSite 2 imageB e1.2.2.2 pcB state_c ?_
    change observation b ⟨.mov .q (.mem {base := some .rsp, disp := 32#64}) (.reg .rax), 5⟩ = _
    simp only [observation, Handle.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      List.nil_append, List.append_nil]
    rw [pcB, spB]
    simp [descriptor, BitVec.add_zero]
  have fourth : Step base c d (base + 12#64, [(false, s.regs.rdi + 1312#64, 8)]) := by
    refine atSite 3 imageC e2.2.2.2 pcC state_d ?_
    change observation c ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 1312#64}), 7⟩ = _
    simp only [observation, Handle.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      List.nil_append, List.append_nil]
    rw [pcC, e2.2.1, e1.1, e0.1]
    simp [BitVec.add_zero, Regs.set]
  have fifth : Step base d e (base + 19#64, [(true, descriptor s + 8#64, 8)]) := by
    refine atSite 4 imageD e3.2.2.2 pcD state_e ?_
    change observation d ⟨.mov .q (.mem {base := some .rsp, disp := 40#64}) (.reg .rax), 5⟩ = _
    simp only [observation, Handle.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      List.nil_append, List.append_nil]
    rw [pcD, spD]
    simp only [Bool.false_eq_true, if_false, BitVec.add_zero]
    change (base + 19#64, [(true, frame s + 0#64 + 40#64, 8)]) = _
    rw [BitVec.add_zero, second]
  have sixth : Step base e f (base + 24#64, []) := by
    refine atSite 5 imageE e4.2.2.2 pcE state_f ?_
    change (e.rip, []) = _
    rw [pcE]
  have seventh : Step base f g (base + 34#64, [(true, descriptor s + 16#64, 8)]) := by
    refine atSite 6 imageF e5.2.2.2 pcF state_g ?_
    change observation f ⟨.mov .q (.mem {base := some .rsp, disp := 48#64}) (.reg .rax), 5⟩ = _
    simp only [observation, Handle.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      List.nil_append, List.append_nil]
    rw [pcF, spF]
    simp only [Bool.false_eq_true, if_false, BitVec.add_zero]
    change (base + 34#64, [(true, frame s + 0#64 + 48#64, 8)]) = _
    rw [BitVec.add_zero, third]
  have eighth : Step base g h (base + 39#64, []) := by
    refine atSite 7 imageG e6.2.2.2 pcG state_h ?_
    change (g.rip, []) = _
    rw [pcG]
  have ninth : Step base h (step ⟨.call (.rel callDelta), 5⟩ h)
      (base + 44#64, [(true, privateStack s, 8)]) := by
    refine atSite 8 imageH e7.2.2.2 pcH rfl ?_
    change (h.rip, [(true, h.regs.rsp - 8#64, 8)]) = _
    rw [pcH, spH, pushed]
  have zero : base + 0#64 = base := BitVec.add_zero _
  change Retires base
    [(base + 0#64, []), (base + 4#64, [(false, s.regs.rsi, 8)]),
      (base + 7#64, [(true, descriptor s, 8)]), (base + 12#64, [(false, s.regs.rdi + 1312#64, 8)]),
      (base + 19#64, [(true, descriptor s + 8#64, 8)]), (base + 24#64, []),
      (base + 34#64, [(true, descriptor s + 16#64, 8)]), (base + 39#64, []),
      (base + 44#64, [(true, privateStack s, 8)])] s _
  rw [zero]
  exact .next first (.next secondStep (.next thirdStep (.next fourth (.next fifth
    (.next sixth (.next seventh (.next eighth (.next ninth (.done _)))))))))

end Libp2p.StreamHandle.X86_64
