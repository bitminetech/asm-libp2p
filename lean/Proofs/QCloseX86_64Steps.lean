import Requirements.QCloseX86_64
import Proofs.MplexHeaderX86_64

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000

private theorem and_full (v : Val) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem subtract (s : Cpu) (running : s.ms = none) :
    let t := step instructions[0]! s
    t.regs = {s.regs with rsp := s.regs.rsp - 40} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 4 ∧ t.ms = none := by
  rw [show instructions[0]! = (⟨.bin .sub .q (.reg .rsp) (.imm 40#64), 4⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    and_full]

theorem load_word (s : Cpu) (running : s.ms = none) (dst src : GPR) (disp : Val) (width : Nat) :
    let t := step ⟨.mov .q (.reg dst) (.mem {base := some src, disp}), width⟩ s
    t.regs = s.regs.set dst (s.mem.readSize .q (s.regs.get src + disp)) ∧
    t.mem = s.mem ∧ t.rip = s.rip + BitVec.ofNat 64 width ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.writeView]

theorem spill_immediate (s : Cpu) (running : s.ms = none)
    (disp word : Val) (width : Nat) :
    let t := step ⟨.mov .q (.mem {base := some .rsp, disp}) (.imm word), width⟩ s
    t.mem = s.mem.writeSize .q (s.regs.rsp + disp) word ∧ t.regs = s.regs ∧
    t.rip = s.rip + BitVec.ofNat 64 width ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Regs.get, Value.trunc, Size.mask, and_full]

theorem move_register (s : Cpu) (running : s.ms = none) (dst src : GPR) (width : Nat) :
    let t := step ⟨.mov .q (.reg dst) (.reg src), width⟩ s
    t.regs = s.regs.set dst (s.regs.get src) ∧ t.mem = s.mem ∧
    t.rip = s.rip + BitVec.ofNat 64 width ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem effective_address (s : Cpu) (running : s.ms = none) :
    let t := step instructions[7]! s
    t.regs = s.regs.set .rdx (s.regs.rsp + 16) ∧ t.mem = s.mem ∧
    t.rip = s.rip + 5 ∧ t.ms = none := by
  rw [show instructions[7]! = (⟨.lea .q .rdx {base := some .rsp, disp := 16#64}, 5⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Value.writeView]

theorem image_agree {base : Val} {m n : Mem} (agreement : Agree m n base image.length)
    (loaded : HasImage base n) : HasImage base m := by
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i inside
  rw [agreement _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem frame_offset (s : Cpu) (i : Nat) :
    frame s + BitVec.ofNat 64 i = privateStack s + BitVec.ofNat 64 (8 + i) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have baseEq : frame s = privateStack s + 8#64 := by
    unfold frame privateStack
    have inner : s.regs.rsp - 48#64 = s.regs.rsp - 40#64 - 8#64 := by
      rw [BitVec.sub_sub]
      rfl
    rw [inner, BitVec.sub_add_cancel]
  rw [baseEq]

theorem slot_frame (s : Cpu) (i : Nat) (fit : 8 * i + 8 ≤ 56) :
    ∀ {a}, Span (slot s i) 8 a → Span (privateStack s) 56 a :=
  fun h => subspan fit h

theorem atSite {base : Val} {s t : Cpu} {event : Event}
    (i : Fin 17) (loaded : HasImage base s.mem) (running : s.ms = none)
    (pc : s.rip = site base i.val)
    (effect : step instructions[i.val]! s = t) (access : observation s instructions[i.val]! = event) :
    Step base s t event := by
  subst t event
  exact .caller i running pc (fetch_site base s i loaded pc)

end Libp2p.QClose.X86_64
