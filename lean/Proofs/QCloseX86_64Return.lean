import Proofs.QCloseX86_64ReturnSteps

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem select_return {base : Val} {s : Cpu} {q : Input}
    (e : Entry base s q) (mid : Cpu) (pc : mid.rip = resume base) (live : mid.ms = none)
    (image : HasImage base mid.mem) (result : mid.regs.rax = status q) :
    ∃ t, Retires base [(site base 9, []), (site base 10, [])] mid t ∧
      t.rip = (if q.fits then site base 11 else site base 15) ∧
      t.regs = mid.regs ∧ t.mem = mid.mem ∧ t.ms = none := by
  let a := step instructions[9]! mid
  let t := step instructions[10]! a
  have ea := test_effect mid live
  have p9 : mid.rip = site base 9 := pc
  have p10 : a.rip = site base 10 := by
    change (step instructions[9]! mid).rip = _
    rw [ea.2.2.2.1, p9, site, BitVec.add_assoc]
    rfl
  have target : a.rip + 2#64 + 20#64 = site base 15 := by
    rw [p10, site, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have loadedA : HasImage base a.mem := ea.2.1.symm ▸ image
  have et := jump_effect a ea.2.2.1 (target.symm ▸ e.abandonCanonical)
  refine ⟨t, .next (atSite 9 image live p9 rfl ?_)
    (.next (atSite 10 loadedA ea.2.2.1 p10 rfl ?_) (.done t)), ?_,
    et.1.trans ea.1, et.2.1.trans ea.2.1, et.2.2.1⟩
  · change (mid.rip, ([] : List QEvent.X86_64.Access)) = _
    rw [p9]
  · change (a.rip, ([] : List QEvent.X86_64.Access)) = _
    rw [p10]
  · have flag : a.flags.zf = (mid.regs.rax == 0) := ea.2.2.2.2.1
    change (step instructions[10]! a).rip = _
    rw [et.2.2.2.1, target, flag, result]
    by_cases yes : q.fits
    · simp [status, yes, p10]
      rw [site, BitVec.add_assoc]; rfl
    · simp [status, yes]

private theorem epilogue {base : Val} {s mid : Cpu} {q : Input}
    (e : Entry base s q) (pc : mid.rip = site base 15) (live : mid.ms = none)
    (image : HasImage base mid.mem) (sp : mid.regs.rsp = frame s)
    (ret : mid.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp) :
    ∃ final, Retires base [(site base 15, []), (site base 16, [(false, s.regs.rsp, 8)])] mid final ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
      final.regs = {mid.regs with rsp := s.regs.rsp + 8#64} ∧ final.mem = mid.mem := by
  let a := step instructions[15]! mid
  let final := step instructions[16]! a
  have ea := finish_stack mid live
  have stack : a.regs.rsp = s.regs.rsp := by
    change (step instructions[15]! mid).regs.rsp = _
    rw [ea.1]
    change mid.regs.rsp + 40#64 = s.regs.rsp
    rw [sp]; exact BitVec.sub_add_cancel _ _
  have returnAddr : a.mem.readSize .q a.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    have m : a.mem = mid.mem := ea.2.1
    rw [stack, m, ret]
  have retEffect := VarintPut.X86_64.return_effect a ea.2.2.2 (returnAddr.symm ▸ e.returnCanonical)
  have p16 : a.rip = site base 16 := by
    change (step instructions[15]! mid).rip = _
    rw [ea.2.2.1, pc, site, BitVec.add_assoc]; rfl
  have imageA : HasImage base a.mem := ea.2.1.symm ▸ image
  refine ⟨final, .next (atSite 15 image live pc rfl ?_)
    (.next (atSite 16 imageA ea.2.2.2 p16 rfl ?_) (.done final)),
    retEffect.1.trans returnAddr, retEffect.2.2.2, ?_, retEffect.2.1.trans ea.2.1⟩
  · change (mid.rip, ([] : List QEvent.X86_64.Access)) = _
    rw [pc]
  · change (a.rip, [(false, a.regs.rsp, 8)]) = _
    rw [p16, stack]
  · change (step (⟨.ret, 1⟩ : Instr) a).regs = _
    rw [retEffect.2.2.1, stack, show a.regs = _ from ea.1]
    rfl

private theorem store_connection {base : Val} {s initial : Cpu} {q : Input}
    (e : Entry base s q) (yes : q.fits) (pc : initial.rip = site base 11)
    (live : initial.ms = none) (sp : initial.regs.rsp = frame s)
    (mem : initial.mem = reservedMemory s q) :
    ∃ u, Retires base
      [(site base 11, [(false, slot s 3, 8)]), (site base 12, [(false, slot s 4, 8)]),
       (site base 13, [(false, slot s 5, 8)]),
       (site base 14, [(true, queueWord s ((reservation q).offset + 16), 8)])] initial u ∧
      u.rip = site base 15 ∧ u.ms = none ∧
      u.regs = ((initial.regs.set .rdx (BitVec.ofNat 64 (reservation q).offset)).set .rcx s.regs.rdi).set .r8 q.connection ∧
      u.mem = initial.mem.writeSize .q (queueWord s ((reservation q).offset + 16)) q.connection := by
  let a := step instructions[11]! initial
  have ea : a.regs = initial.regs.set .rdx (BitVec.ofNat 64 (reservation q).offset) ∧ a.mem = initial.mem ∧
      a.rip = initial.rip + 5#64 ∧ a.ms = none := by
    change let t := step (⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16#64}), 5⟩ : Instr) initial; _
    have eff := MplexHeader.X86_64.reload initial live .rdx 16#64 5
    refine ⟨eff.1.trans ?_, eff.2⟩
    apply congrArg (initial.regs.set .rdx)
    rw [mem, sp]
    exact (congrArg (fun a : Val => (reservedMemory s q).readSize .q a) (frame_offset s 16)).trans
      (allocated_after e yes)
  have p12 : a.rip = site base 12 := by
    have h : a.rip = initial.rip + 5#64 := ea.2.2.1
    rw [h, pc, site, BitVec.add_assoc]
    rfl
  let b := step instructions[12]! a
  have eb : b.regs = a.regs.set .rcx (s.regs.rdi) ∧ b.mem = a.mem ∧
      b.rip = a.rip + 5#64 ∧ b.ms = none := by
    change let t := step (⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24#64}), 5⟩ : Instr) a; _
    have eff := MplexHeader.X86_64.reload a ea.2.2.2 .rcx 24#64 5
    refine ⟨eff.1.trans ?_, eff.2⟩
    apply congrArg (a.regs.set .rcx)
    rw [ea.2.1, mem, ea.1, Regs.set, sp]
    exact (congrArg (fun a : Val => (reservedMemory s q).readSize .q a) (frame_offset s 24)).trans
      (queue_after e)
  have p13 : b.rip = site base 13 := by
    have h : b.rip = a.rip + 5#64 := eb.2.2.1
    rw [h, p12, site, BitVec.add_assoc]
    rfl
  let c := step instructions[13]! b
  have ec : c.regs = b.regs.set .r8 (q.connection) ∧ c.mem = b.mem ∧
      c.rip = b.rip + 5#64 ∧ c.ms = none := by
    change let t := step (⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 32#64}), 5⟩ : Instr) b; _
    have eff := MplexHeader.X86_64.reload b eb.2.2.2 .r8 32#64 5
    refine ⟨eff.1.trans ?_, eff.2⟩
    apply congrArg (b.regs.set .r8)
    rw [eb.2.1, ea.2.1, mem, eb.1, ea.1, Regs.set]
    change (reservedMemory s q).readSize .q (initial.regs.rsp + 32#64) = _
    rw [sp]
    exact (congrArg (fun a : Val => (reservedMemory s q).readSize .q a) (frame_offset s 32)).trans
      (handle_after e)
  have p14 : c.rip = site base 14 := by
    have h : c.rip = b.rip + 5#64 := ec.2.2.1
    rw [h, p13, site, BitVec.add_assoc]
    rfl
  let u := step instructions[14]! c
  have effect := write_handle c ec.2.2.2
  have address : c.regs.rcx + c.regs.rdx + 16#64 = queueWord s ((reservation q).offset + 16) := by
    rw [ec.1, eb.1, ea.1]
    change s.regs.rdi + BitVec.ofNat 64 (reservation q).offset + 16#64 = _
    rw [queueWord, BitVec.ofNat_add, BitVec.add_assoc]
  have word : c.regs.r8 = q.connection := by rw [ec.1]; rfl
  have starting : HasImage base initial.mem := mem.symm ▸ code_after e
  have inA : HasImage base a.mem := ea.2.1.symm ▸ starting
  have inB : HasImage base b.mem := eb.2.1.symm ▸ inA
  have inC : HasImage base c.mem := ec.2.1.symm ▸ inB
  have ev11 : Step base initial a (site base 11, [(false, slot s 3, 8)]) := by
    apply atSite 11 starting live pc rfl
    simp only [show instructions[(⟨11, by decide⟩ : Fin 17).val]! =
      (⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16#64}), 5⟩ : Instr) from rfl,
      observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      Bool.false_eq_true, if_false, List.append_nil, pc, sp]
    change (_, [(false, frame s + 0#64 + 16#64, 8)]) = (_, [(false, slot s 3, 8)])
    rw [BitVec.add_zero]
    exact congrArg (fun a => (site base 11, [(false, a, 8)])) (frame_offset s 16)
  have ev12 : Step base a b (site base 12, [(false, slot s 4, 8)]) := by
    apply atSite 12 inA ea.2.2.2 p12 rfl
    simp only [show instructions[(⟨12, by decide⟩ : Fin 17).val]! =
      (⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24#64}), 5⟩ : Instr) from rfl,
      observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      Bool.false_eq_true, if_false, List.append_nil, p12, ea.1, Regs.set, sp]
    change (_, [(false, frame s + 0#64 + 24#64, 8)]) = (_, [(false, slot s 4, 8)])
    rw [BitVec.add_zero]
    exact congrArg (fun a => (site base 12, [(false, a, 8)])) (frame_offset s 24)
  have ev13 : Step base b c (site base 13, [(false, slot s 5, 8)]) := by
    apply atSite 13 inB eb.2.2.2 p13 rfl
    simp only [show instructions[(⟨13, by decide⟩ : Fin 17).val]! =
      (⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 32#64}), 5⟩ : Instr) from rfl,
      observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      Bool.false_eq_true, if_false, List.append_nil, p13, eb.1, ea.1, Regs.set, sp]
    change (_, [(false, frame s + 0#64 + 32#64, 8)]) = (_, [(false, slot s 5, 8)])
    rw [BitVec.add_zero]
    exact congrArg (fun a => (site base 13, [(false, a, 8)])) (frame_offset s 32)
  have ev14 : Step base c u
      (site base 14, [(true, queueWord s ((reservation q).offset + 16), 8)]) := by
    apply atSite 14 inC ec.2.2.2 p14 rfl
    simp only [show instructions[(⟨14, by decide⟩ : Fin 17).val]! =
      (⟨.mov .q (.mem {base := some .rcx, index := some .rdx, disp := 16#64}) (.reg .r8), 5⟩ : Instr) from rfl,
      observation, QEvent.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes,
      Bool.false_eq_true, if_false, List.nil_append, p14]
    change (_, [(true, c.regs.rcx + c.regs.rdx * 1#64 + 16#64, 8)]) = _
    rw [BitVec.mul_one, address]
  refine ⟨u, .next ev11 (.next ev12 (.next ev13 (.next ev14 (.done u)))), ?_,
    effect.2.2.2, ?_, ?_⟩
  · change (step instructions[14]! c).rip = _
    rw [effect.2.2.1, p14, site, BitVec.add_assoc]; rfl
  · change (step instructions[14]! c).regs = _
    rw [effect.2.1, ec.1, eb.1, ea.1]
  · change (step instructions[14]! c).mem = _
    rw [effect.1, address, word, ec.2.1, eb.2.1, ea.2.1]

theorem return_run {base : Val} {s mid : Cpu} {q : Input}
    (e : Entry base s q) (pc : mid.rip = resume base) (live : mid.ms = none)
    (sp : mid.regs.rsp = frame s) (result : mid.regs.rax = status q)
    (mem : mid.mem = reservedMemory s q) :
    ∃ final, Retires base (returnTrace base s q) mid final ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.regs.rax = status q ∧
      final.mem = finalMemory base s q := by
  obtain ⟨split, ran, nextPC, regs, splitMem, splitLive⟩ := select_return e mid pc live
    (mem.symm ▸ code_after e) result
  have splitSP : split.regs.rsp = frame s := (congrArg Regs.rsp regs).trans sp
  have memory : split.mem = reservedMemory s q := splitMem.trans mem
  by_cases yes : q.fits
  · rw [if_pos yes] at nextPC
    obtain ⟨built, work, atEnd, endLive, endRegs, endMem⟩ :=
      store_connection e yes nextPC splitLive splitSP memory
    have spBuilt : built.regs.rsp = frame s := by rw [endRegs]; exact splitSP
    have isolated : ∀ a, MplexHeader.Span s.regs.rsp 8 a →
        MplexHeader.Span (queueWord s ((reservation q).offset + 16)) 8 a → False := by
      have fit : (reservation q).offset + 16 + 8 ≤ q.header.size.toNat := connection_fits q yes
      intro a hs hw
      rw [← original_rsp s] at hs
      exact e.stateFrame _ (subspan fit hw) (slot_frame s 6 (by decide) hs)
    have returnWord : built.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      (congrArg (fun m : Mem => m.readSize .q s.regs.rsp) endMem).trans
        ((readWord_disjoint _ _ _ _ isolated).trans
          ((congrArg (fun m : Mem => m.readSize .q s.regs.rsp) memory).trans (old_return e)))
    have code : HasImage base built.mem := by
      rw [endMem, memory]
      apply image_agree _ (code_after e)
      exact (show Agree (reservedMemory s q) (reservedMemory s q) base image.length from fun _ _ => rfl).writeWord
        (fun a h k => e.stateWrapper _ (subspan (connection_fits q yes) k) h)
    obtain ⟨final, finish, finPC, finLive, finRegs, finMem⟩ := epilogue e atEnd endLive code spBuilt returnWord
    refine ⟨final, ?_, finPC, finLive, ?_, ?_, ?_⟩
    · simpa only [returnTrace, if_pos yes] using append_trace ran (append_trace work finish)
    · rw [finRegs]
    · rw [finRegs, endRegs]
      exact (congrArg Regs.rax regs).trans result
    · rw [finMem, endMem, memory, reserved_ok e yes]
      simp only [finalMemory, reference, if_pos yes, queueWrites]
      rfl
  · rw [if_neg yes] at nextPC
    have returnWord : split.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [memory, old_return e]
    obtain ⟨final, finish, finPC, finLive, finRegs, finMem⟩ :=
      epilogue e nextPC splitLive (memory.symm ▸ code_after e) splitSP returnWord
    refine ⟨final, ?_, finPC, finLive, ?_, ?_, ?_⟩
    · simpa only [returnTrace, if_neg yes, List.nil_append] using append_trace ran finish
    · rw [finRegs]
    · rw [finRegs, regs]; exact result
    · rw [finMem, memory, reserved_denied e yes]
      simp [finalMemory, reference, yes]

end Libp2p.QClose.X86_64
