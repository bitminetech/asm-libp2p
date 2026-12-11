import Proofs.StreamX86_64Call

namespace Libp2p.Stream.X86_64

open X86
open MplexHeader (Disjoint Span)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

def afterCall (s : Cpu) (g : Geometry) : Cpu := Slot.X86_64.finalState (afterSetup s) (slotTable g)

def afterAdjust (s : Cpu) (g : Geometry) : Cpu := step instructions[10]! (afterCall s g)

def finalState (s : Cpu) (g : Geometry) : Cpu := step instructions[11]! (afterAdjust s g)

omit placement in
theorem return_agree {base : Val} {s : Cpu} {g : Geometry} {p : Val} {n : Nat}
    (frameSeparate : Disjoint p n (privateStack s) 72)
    (outputSeparate : Disjoint p n s.regs.rdx 8) :
    Agree (returnMemory base s g) s.mem p n :=
  Agree.writeWord (spent_agree base s frameSeparate) outputSeparate

theorem return_word {base : Val} {s : Cpu} {g : Geometry}
    (entry : Entry base s extent g) :
    (returnMemory base s g).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have h : Agree (returnMemory base s g) (spent base s) s.regs.rsp 8 :=
    Agree.writeWord (fun _ _ => rfl) (fun a h b =>
      entry.outputFrame a b (slot_in_frame s 4 a ((slot4 s).symm ▸ h)))
  change (returnMemory base s g).readSize .q s.regs.rsp = _
  rw [show (returnMemory base s g).readSize .q s.regs.rsp =
      (spent base s).readSize .q s.regs.rsp from
      Mem.readN_congr _ _ _ 8 (fun i hi => h _ ⟨i, hi, rfl⟩)]
  calc
    _ = (spent base s).readSize .q (slot s 4) := by rw [slot4]
    _ = _ := spent_read base s 4

theorem serial {base : Val} {s : Cpu} {g : Geometry} (entry : Entry base s extent g) :
    Retires base (trace base s g) s (finalState s g) ∧
      (finalState s g).rip = s.mem.readSize .q s.regs.rsp ∧
      (finalState s g).regs.rsp = s.regs.rsp + 8#64 ∧ (finalState s g).ms = none ∧
      (finalState s g).regs.rax = 0 ∧ (finalState s g).mem = returnMemory base s g := by
  obtain ⟨ran, pc, sp, live, zero, memory⟩ := called entry
  change (afterCall s g).rip = _ at pc
  change (afterCall s g).regs.rsp = _ at sp
  change (afterCall s g).ms = _ at live
  change (afterCall s g).regs.rax = _ at zero
  change (afterCall s g).mem = _ at memory
  have oldCode : HasImage base (afterCall s g).mem := by
    rw [memory]
    exact image_agree (return_agree entry.wrapperFrame
      (fun a code out => entry.outputWrapper a out code)) entry.wrapper
  have adjust : (afterAdjust s g).regs = (afterCall s g).regs.set .rsp ((afterCall s g).regs.rsp + 56#64) ∧
      (afterAdjust s g).mem = (afterCall s g).mem ∧
      (afterAdjust s g).rip = (afterCall s g).rip + 4#64 ∧ (afterAdjust s g).ms = none :=
    MplexHeader.X86_64.add_effect _ live .rsp 56
  have stack : (afterAdjust s g).regs.rsp = s.regs.rsp := by
    rw [adjust.1]
    change (afterCall s g).regs.rsp + 56#64 = s.regs.rsp
    rw [sp, frame, BitVec.sub_add_cancel]
  have afterPC : (afterAdjust s g).rip = base + 57#64 := by
    rw [adjust.2.2.1, pc, BitVec.add_assoc]
    rfl
  have loaded : HasImage base (afterAdjust s g).mem := by rw [adjust.2.1]; exact oldCode
  have target : (afterAdjust s g).mem.readSize .q (afterAdjust s g).regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
    rw [stack, adjust.2.1, memory, return_word entry]
  have canon : canonical ((afterAdjust s g).mem.readSize .q (afterAdjust s g).regs.rsp) = true :=
    target.symm ▸ entry.returnPC
  have ret := VarintPut.X86_64.return_effect (afterAdjust s g) adjust.2.2.2 canon
  have adjustStep : Step base (afterCall s g) (afterAdjust s g) (base + 53#64, []) := by
    apply atSite (i := 10) oldCode live pc rfl
    change ((afterCall s g).rip, []) = _
    rw [pc]
  have retStep : Step base (afterAdjust s g) (finalState s g)
      (base + 57#64, [(false, s.regs.rsp, 8)]) := by
    apply atSite (i := 11) loaded adjust.2.2.2 afterPC rfl
    change ((afterAdjust s g).rip, [(false, (afterAdjust s g).regs.rsp, 8)]) = _
    rw [afterPC, stack]
  refine ⟨append ran (.next adjustStep (.next retStep (.done _))), ret.1.trans target,
    ?_, ret.2.2.2, ?_, ret.2.1.trans (adjust.2.1.trans memory)⟩
  · change (step ⟨.ret, 1⟩ (afterAdjust s g)).regs.rsp = _
    rw [ret.2.2.1]
    change (afterAdjust s g).regs.rsp + 8#64 = _
    rw [stack]
  · change (step ⟨.ret, 1⟩ (afterAdjust s g)).regs.rax = _
    rw [ret.2.2.1, adjust.1]
    exact zero

end Libp2p.Stream.X86_64
