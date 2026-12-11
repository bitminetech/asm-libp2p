import Requirements.PeerX86_64
import Proofs.ConnHandleX86_64Steps

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader.X86_64 (spill call_effect)
open ConnHandle.X86_64 (subtract load_word set_descriptor)

variable [placement : Placement]

set_option linter.unusedSimpArgs false in
omit placement in
theorem move_arg (s : Cpu) (running : s.ms = none) (dst src : GPR) :
    let a := step ⟨.mov .q (.reg dst) (.reg src), 3⟩ s
    a.regs = s.regs.set dst (s.regs.get src) ∧
      a.mem = s.mem ∧ a.rip = s.rip + 3#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc, Size.mask]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]

set_option linter.unusedSimpArgs false in
omit placement in
theorem stride_word (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.mov .q (.mem {base := some .rsp, disp := 48#64}) (.imm 184#64), 9⟩ s
    a.regs = s.regs ∧ a.mem = s.mem.writeSize .q (s.regs.rsp + 48#64) 184#64 ∧
      a.rip = s.rip + 9#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Value.trunc, Size.mask,
    Ea.addr, Ea.offset, Regs.get, Cpu.writeMem]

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
    have inner : s.regs.rsp - 96#64 = s.regs.rsp - 88#64 - 8#64 := by
      rw [BitVec.sub_sub]
      rfl
    rw [inner, BitVec.sub_add_cancel]
  rw [baseEq]

private theorem spill_safe {base : Val} {s : Cpu} (apart : MplexHeader.Disjoint base image.length (privateStack s) 104)
    (i : Nat) (fit : 8 + i + 8 ≤ 104) :
    MplexHeader.Disjoint base image.length (frame s + BitVec.ofNat 64 i) 8 := by
  rw [frame_offset]
  intro a code stack
  exact apart a code (MplexHeader.subspan (offset := 8 + i) fit stack)

theorem atSite {base : Val} {s t : Cpu} {event : Slot.X86_64.Event}
    (i : Fin 25) (loaded : HasImage base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (effect : step instructions[i.val]! s = t) (access : observation s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  exact .caller (.exec i running pc (fetch_site base s i loaded pc))

set_option linter.unusedSimpArgs false in
omit placement in
theorem subtract_frame (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.bin .sub .q (.reg .rsp) (.imm 88#64), 4⟩ s
    a.regs = {s.regs with rsp := s.regs.rsp - 88#64} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    BitVec.and_allOnes]
  have full (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
  rw [full, full]

set_option linter.unusedSimpArgs false in
omit placement in
theorem set_temporary (s : Cpu) (running : s.ms = none) :
    let a := step ⟨.lea .q .rcx {base := some .rsp, disp := 72#64}, 5⟩ s
    a.regs = s.regs.set .rcx (s.regs.rsp + 72#64) ∧
      a.mem = s.mem ∧ a.rip = s.rip + 5#64 ∧ a.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

end Libp2p.Peer.X86_64
