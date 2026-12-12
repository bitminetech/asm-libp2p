import Requirements.OnAppScoreX86_64
import Proofs.PeerX86_64Setup

namespace Libp2p.OnAppScore.X86_64

open X86
open MplexHeader (Disjoint subspan)
open MplexHeader.X86_64 (spill call_effect)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

omit placement in
theorem frame_from_stack (s : Cpu) (off : Nat) :
    frame s + BitVec.ofNat 64 off = stack s + BitVec.ofNat 64 (104 + off) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have eq : frame s = stack s + 104 := by unfold frame stack; bv_omega
  rw [eq]
  rfl

omit placement in
theorem child_from_stack (s : Cpu) : childSP s = stack s + 96 := by
  unfold childSP stack
  bv_omega

omit placement in
theorem child_from_frame (s : Cpu) : childSP s = frame s - 8 := by
  unfold childSP frame
  bv_omega

theorem image_agree {base : Val} {m n : Mem} (same : Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i member
  rw [same _ ⟨i,List.mem_range.mp member,rfl⟩]

variable [peerPlacement : Peer.X86_64.Placement]

omit placement peerPlacement in
theorem before_agree (base : Val) (s : Cpu) {p n} (apart : Disjoint p n (stack s) 168) :
    Agree (before base s) s.mem p n := by
  unfold before
  apply Agree.writeWord
  · apply Agree.writeWord
    · apply Agree.writeWord (fun _ _ => rfl)
      rw [show frame s + 32 = stack s + BitVec.ofNat 64 (104+32) from frame_from_stack s 32]
      exact fun a data written => apart a data (subspan (offset := 136) (by decide) written)
    · rw [show frame s + 40 = stack s + BitVec.ofNat 64 (104+40) from frame_from_stack s 40]
      exact fun a data written => apart a data (subspan (offset := 144) (by decide) written)
  · rw [child_from_stack]
    exact fun a data written => apart a data (subspan (offset := 96) (by decide) written)

omit placement peerPlacement in
private theorem lea_output (s : Cpu) (running : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ s =
      { s with regs := s.regs.set .rdx (s.regs.rsp + 48), rip := s.rip + 5 } := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

private theorem retire {base : Val} {s t : Cpu} (i : Fin 15) (loaded : HasImage base s.mem)
    (run : s.ms = none) (pc : s.rip = site base i) (exec : step instructions[i.val]! s = t) :
    Step base s t (Peer.X86_64.observation s instructions[i.val]!) :=
  exec ▸ Step.wrapper i run pc (fetch_site base s i loaded pc)

theorem checked_setup {base s extent g} (e : Entry base s extent g) :
    Retires base (setupTrace base s) s (ready base s) ∧ (ready base s).ms = none := by
  let a := step ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ s
  let b := step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ a
  let c := step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩ b
  let d := step ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ c
  let f := step ⟨.call (.rel (callDelta : Val)), 5⟩ d
  have ha : a.regs = {s.regs with rsp := frame s} ∧ a.mem = s.mem ∧
      a.rip = s.rip + 4 ∧ a.ms = none := ConnHandle.X86_64.subtract s e.running
  have hb : b.mem = a.mem.writeSize .q (a.regs.rsp + 32) (node a) ∧ b.regs = a.regs ∧
      b.rip = a.rip + 5 ∧ b.ms = none := spill a ha.2.2.2 .rdi 32 5
  have hc : c.mem = b.mem.writeSize .q (b.regs.rsp + 40) (input b) ∧ c.regs = b.regs ∧
      c.rip = b.rip + 5 ∧ c.ms = none := spill b hb.2.2.2 .rsi 40 5
  have hd : d = { c with regs := c.regs.set .rdx (c.regs.rsp + 48), rip := c.rip + 5 } :=
    lea_output c hc.2.2.2
  have pa : a.rip = site base 1 := by rw [ha.2.2.1, e.entryPC]; rfl
  have pb : b.rip = site base 2 := by rw [hb.2.2.1, pa, site, BitVec.add_assoc]; rfl
  have pc : c.rip = site base 3 := by rw [hc.2.2.1, pb, site, BitVec.add_assoc]; rfl
  have pd : d.rip = site base 4 := by rw [hd, pc, site, BitVec.add_assoc]; rfl
  have dsp : d.regs.rsp = frame s := by rw [hd, hc.2.1, hb.2.1, ha.1]; rfl
  have target : d.rip + 5 + callDelta = leaf base := by
    rw [pd]
    change base + 19#64 + 5#64 + callDelta = _
    rw [BitVec.add_assoc base]
    exact call_target base
  have hf : f.rip = d.rip + 5 + callDelta ∧
      f.regs = {d.regs with rsp := d.regs.rsp - 8} ∧
      f.mem = d.mem.writeSize .q (d.regs.rsp - 8) (d.rip + 5) ∧ f.ms = none :=
    call_effect d (hd.symm ▸ hc.2.2.2) callDelta (target.symm ▸ e.peerPC)
  have saved (m : Mem) (off : Nat) (fit : 104 + off + 8 ≤ 168) (v : Val)
      (image : HasImage base m) : HasImage base (m.writeSize .q (frame s + BitVec.ofNat 64 off) v) := by
    apply image_agree (Agree.writeWord (fun _ _ => rfl) ?_) image
    rw [frame_from_stack]
    exact fun p code data => e.codeStack p code (subspan fit data)
  have memB : b.mem = s.mem.writeSize .q (frame s + 32) (node s) := by
    rw [hb.1, ha.2.1]
    change s.mem.writeSize .q (a.regs.rsp + 32) a.regs.rdi = _
    rw [ha.1]
  have memC : c.mem = b.mem.writeSize .q (frame s + 40) (input s) := by
    rw [hc.1]
    change b.mem.writeSize .q (b.regs.rsp + 40) b.regs.rsi = _
    rw [hb.2.1, ha.1]
  have imgA : HasImage base a.mem := ha.2.1.symm ▸ e.loaded
  have imgB : HasImage base b.mem := memB.symm ▸ saved s.mem 32 (by decide) (node s) e.loaded
  have imgC : HasImage base c.mem := memC.symm ▸ saved b.mem 40 (by decide) (input s) imgB
  have imgD : HasImage base d.mem := by rw [hd]; exact imgC
  have frameA : a.regs.rsp = frame s := congrArg Regs.rsp ha.1
  have frameB : b.regs.rsp = frame s := (congrArg Regs.rsp hb.2.1).trans frameA
  have regsF : f.regs = (ready base s).regs := by
    rw [hf.2.1, dsp, hd, hc.2.1, hb.2.1, ha.1, ← child_from_frame]
    rfl
  have memF : f.mem = (ready base s).mem := by
    have dm : d.mem = c.mem := by rw [hd]
    rw [hf.2.2.1, dsp, ← child_from_frame, dm, memC, memB, pd, site, BitVec.add_assoc]
    rfl
  have spill_full (k : Cpu) (live : k.ms = none) (reg : GPR) (off : Val) :
      step ⟨.mov .q (.mem {base := some .rsp, disp := off}) (.reg reg), 5⟩ k =
        { k with mem := k.mem.writeSize .q (k.regs.rsp + off) (k.regs.get reg), rip := k.rip + 5 } := by
    simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask,
      show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have call_full : f =
      { d with
        rip := d.rip + 5 + callDelta
        regs := {d.regs with rsp := d.regs.rsp - 8}
        mem := d.mem.writeSize .q (d.regs.rsp - 8) (d.rip + 5) } := by
    change step _ d = _
    simp [step, Cpu.stopped, Op.lockIllegal, show d.ms = none from hd.symm ▸ hc.2.2.2,
      Cpu.push, Cpu.setReg, Cpu.writeMem, Cpu.setRip, Regs.get, Regs.set,
      show canonical (d.rip + 5#64 + callDelta) = true from target.symm ▸ e.peerPC,
      Value.writeView, Value.trunc, Size.mask]
  have eqF : f = ready base s := by
    have spill_b : b = _ := spill_full a ha.2.2.2 .rdi 32
    have spill_c : c = _ := spill_full b hb.2.2.2 .rsi 40
    have other : f = {a with regs := f.regs, rip := f.rip, mem := f.mem} := by
      rw [call_full, hd, spill_c, spill_b]
    rw [other, regsF, memF, hf.1, target]
    rfl
  refine ⟨eqF ▸ ?_, eqF ▸ hf.2.2.2⟩
  have r0 := retire (base := base) 0 e.loaded e.running (show s.rip = site base 0 by rw [e.entryPC]; simp [site, offsets]) (show _ = a from rfl)
  have r1 := retire (base := base) 1 imgA ha.2.2.2 pa (show _ = b from rfl)
  have r2 := retire (base := base) 2 imgB hb.2.2.2 pb (show _ = c from rfl)
  have r3 := retire (base := base) 3 imgC hc.2.2.2 pc (show _ = d from rfl)
  have r4 := retire (base := base) 4 imgD (hd.symm ▸ hc.2.2.2) pd (show _ = f from rfl)
  have simplify_r1 : Peer.X86_64.observation a instructions[(1 : Fin 15).val]! =
      (site base 1, [(true, frame s + 32, 8)]) := by
    change Peer.X86_64.observation a (Instr.mk (.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi)) 5) = _
    simp [Peer.X86_64.observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes, frameA, pa]
  have simplify_r2 : Peer.X86_64.observation b instructions[(2 : Fin 15).val]! =
      (site base 2, [(true, frame s + 40, 8)]) := by
    change Peer.X86_64.observation b (Instr.mk (.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi)) 5) = _
    simp [Peer.X86_64.observation, Slot.X86_64.observation, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, Size.bytes, frameB, pb]
  change Step base s a (s.rip, []) at r0
  change Step base c d (c.rip, []) at r3
  change Step base d f (d.rip, [(true,d.regs.rsp - 8,8)]) at r4
  rw [show s.rip = site base 0 by rw [e.entryPC]; simp [site, offsets]] at r0
  rw [simplify_r1] at r1
  rw [simplify_r2] at r2
  rw [pc] at r3
  rw [pd,dsp,← child_from_frame] at r4
  exact .next r0 (.next r1 (.next r2 (.next r3 (.next r4 (.done f)))))

end Libp2p.OnAppScore.X86_64
