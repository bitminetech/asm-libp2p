import Models.HandleX86_64
import Proofs.SlotX86_64Steps

namespace Libp2p.Handle.X86_64
open X86
open Libp2p.Slot.X86_64 (advanced cleared trunc_double writtenDouble)
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_load mov_store mov_reg
  return_step zero_reg32)

def shift (s : Cpu) (kind : ShiftKind) (dst : GPR) (count : Nat) (value : Val) : Cpu :=
  let old := s.regs.get dst
  let (cf, s₁) := s.undefBit
  let (of, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  advanced ((s₃.setFlags (Flags.shiftFlags kind .q old value count cf of af s.flags)).setReg .q dst value) 4

def effect (i : Fin 12) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => advanced (s.setReg .q .rcx (s.mem.readSize .q s.regs.rsi)) 3
  | 1 => advanced (s.setReg .q .rax s.regs.rcx) 3
  | 2 =>
    let right := s.mem.readSize .q (s.regs.rsi + 8)
    advanced ((s.setFlags (Flags.sub .q s.regs.rax right s.flags)).setReg .q .rax (s.regs.rax - right)) 4
  | 3 => multiplied s .rax s.regs.rax (s.mem.readSize .q (s.regs.rsi + 16)) 5
  | 4 => shift s .shr .rax 5 (s.regs.rax >>> (5 : Nat))
  | 5 => advanced (s.setReg .d .rax (Value.trunc .d s.regs.rax)) 2
  | 6 => advanced (s.setReg .d .rcx (s.mem.readSize .d (s.regs.rdi + s.regs.rcx))) 3
  | 7 => shift s .shl .rcx 32 (s.regs.rcx <<< (32 : Nat))
  | 8 =>
    let value := s.regs.rax ||| s.regs.rcx
    advanced ((s.undefBit.2.setFlags (Flags.logic .q value s.undefBit.1 s.flags)).setReg .q .rax value) 3
  | 9 => advanced { s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax } 3
  | 10 => cleared s
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

structure Frame (width : Nat) (s t : Cpu) : Prop where
  sp : t.regs.rsp = s.regs.rsp
  running : t.ms = s.ms
  state : t.regs.rdi = s.regs.rdi
  descriptor : t.regs.rsi = s.regs.rsi
  output : t.regs.rdx = s.regs.rdx
  pc : t.rip = s.rip + BitVec.ofNat 64 width

theorem frame_0 (s : Cpu) : Frame 3 s (effect 0 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_0 (s : Cpu) : (effect 0 s).mem = s.mem := rfl

theorem frame_1 (s : Cpu) : Frame 3 s (effect 1 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_1 (s : Cpu) : (effect 1 s).mem = s.mem := rfl

theorem frame_2 (s : Cpu) : Frame 4 s (effect 2 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_2 (s : Cpu) : (effect 2 s).mem = s.mem := rfl

theorem frame_3 (s : Cpu) : Frame 5 s (effect 3 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_3 (s : Cpu) : (effect 3 s).mem = s.mem := rfl

theorem frame_4 (s : Cpu) : Frame 4 s (effect 4 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_4 (s : Cpu) : (effect 4 s).mem = s.mem := rfl

theorem frame_5 (s : Cpu) : Frame 2 s (effect 5 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_5 (s : Cpu) : (effect 5 s).mem = s.mem := rfl

theorem frame_6 (s : Cpu) : Frame 3 s (effect 6 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_6 (s : Cpu) : (effect 6 s).mem = s.mem := rfl

private theorem shift_frame (s : Cpu) (kind : ShiftKind) (r : GPR) (count : Nat) (value : Val)
    (writable : r = .rax ∨ r = .rcx) : Frame 4 s (shift s kind r count value) := by
  rcases writable with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem frame_7 (s : Cpu) : Frame 4 s (effect 7 s) :=
  shift_frame s .shl .rcx 32 (s.regs.rcx <<< (32 : Nat)) (Or.inr rfl)

private theorem shift_mem (s : Cpu) (kind : ShiftKind) (r : GPR) (count : Nat) (value : Val) :
    (shift s kind r count value).mem = s.mem := rfl

theorem mem_7 (s : Cpu) : (effect 7 s).mem = s.mem :=
  shift_mem s .shl .rcx 32 (s.regs.rcx <<< (32 : Nat))

theorem frame_8 (s : Cpu) : Frame 3 s (effect 8 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_8 (s : Cpu) : (effect 8 s).mem = s.mem := rfl

theorem frame_9 (s : Cpu) : Frame 3 s (effect 9 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem frame_10 (s : Cpu) : Frame 2 s (effect 10 s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mem_10 (s : Cpu) : (effect 10 s).mem = s.mem := rfl

theorem mem_11 (s : Cpu) : (effect 11 s).mem = s.mem := rfl

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 12) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 11 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := mov_load s .rcx .rsi 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact mov_reg s .rax .rcx 3 running
  · change step ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Flags.subResult, effect, advanced]
  · change step ⟨.imulr .q .rax (.mem {base := some .rsi, disp := 16}) none, 5⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Ea.addr, Ea.offset, Regs.get, imul_low, multiplied, effect]
  · change step ⟨.shift .shr .q (.reg .rax) (.imm8 5), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]
  · change step ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, effect, advanced]
  · change step ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi, index := some .rcx}), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Scale.toVal, effect, advanced]
  · change step ⟨.shift .shl .q (.reg .rcx) (.imm8 32), 4⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Regs.get, Flags.shiftCount, shift, effect, advanced]
  · change step ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩ s = _
    simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get, effect, advanced]
  · have h := mov_store s .rax .rdx 0#64 3 running
    rw [BitVec.add_zero] at h
    exact h
  · exact zero_reg32 s .rax 2 running
  · exact return_step s running (returning rfl)

end Libp2p.Handle.X86_64
