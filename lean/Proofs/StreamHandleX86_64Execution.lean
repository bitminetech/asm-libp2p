import Proofs.StreamHandleX86_64Call

namespace Libp2p.StreamHandle.X86_64

open X86
open MplexHeader (Disjoint Span)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

def afterCall (s : Cpu) : Cpu := Handle.X86_64.finalState (afterSetup s)

def afterAdjust (s : Cpu) : Cpu := step instructions[9]! (afterCall s)

def finalState (s : Cpu) : Cpu := step instructions[10]! (afterAdjust s)

theorem leaf_trace {base : Val} {s : Cpu} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Handle.X86_64.trace (leaf base) (afterSetup s) (leafSelection pick) = leafTrace base s pick := by
  obtain ⟨_, _, _, node, desc, output, stack, _⟩ := checked_setup entry
  unfold Handle.X86_64.trace leafTrace
  apply List.map_congr_left
  intro i hi
  unfold Handle.X86_64.expect
  have bounds := List.mem_range.mp hi
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    <;> simp only [node, desc, output, stack, Handle.X86_64.offset, leafSelection, inputOffset]
    <;> rfl

omit placement in
theorem return_agree {base : Val} {s : Cpu} {pick : Selection extent} {p : Val} {n : Nat}
    (frameSeparate : Disjoint p n (privateStack s) 72)
    (outputSeparate : Disjoint p n s.regs.rdx 8) :
    Agree (returnMemory base s pick) s.mem p n :=
  Agree.writeWord (spent_agree base s frameSeparate) outputSeparate

theorem return_word {base : Val} {s : Cpu} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    (returnMemory base s pick).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have h : Agree (returnMemory base s pick) (spent base s) s.regs.rsp 8 :=
    Agree.writeWord (fun _ _ => rfl) (fun a h b =>
      entry.outputFrame a b (slot_in_frame s 4 a ((slot4 s).symm ▸ h)))
  change (returnMemory base s pick).readSize .q s.regs.rsp = _
  rw [show (returnMemory base s pick).readSize .q s.regs.rsp =
      (spent base s).readSize .q s.regs.rsp from
      Mem.readN_congr _ _ _ 8 (fun i hi => h _ ⟨i, hi, rfl⟩)]
  calc
    _ = (spent base s).readSize .q (slot s 4) := by rw [slot4]
    _ = _ := spent_read base s 4

theorem serial {base : Val} {s : Cpu} {pick : Selection extent} (entry : Entry base s extent pick) :
    Retires base (trace base s pick) s (finalState s) ∧
      (finalState s).rip = s.mem.readSize .q s.regs.rsp ∧
      (finalState s).regs.rsp = s.regs.rsp + 8#64 ∧ (finalState s).ms = none ∧
      (finalState s).regs.rax = 0 ∧ (finalState s).mem = returnMemory base s pick := by
  obtain ⟨ran, pc, sp, live, zero, memory⟩ := called entry
  change (afterCall s).rip = _ at pc
  change (afterCall s).regs.rsp = _ at sp
  change (afterCall s).ms = _ at live
  change (afterCall s).regs.rax = _ at zero
  change (afterCall s).mem = _ at memory
  have oldCode : HasImage base (afterCall s).mem := by
    rw [memory]
    exact image_agree (return_agree entry.wrapperFrame
      (fun a code out => entry.outputWrapper a out code)) entry.wrapper
  have adjust : (afterAdjust s).regs = (afterCall s).regs.set .rsp ((afterCall s).regs.rsp + 56#64) ∧
      (afterAdjust s).mem = (afterCall s).mem ∧
      (afterAdjust s).rip = (afterCall s).rip + 4#64 ∧ (afterAdjust s).ms = none :=
    MplexHeader.X86_64.add_effect _ live .rsp 56
  have stack : (afterAdjust s).regs.rsp = s.regs.rsp := by
    rw [adjust.1]
    change (afterCall s).regs.rsp + 56#64 = s.regs.rsp
    rw [sp, frame, BitVec.sub_add_cancel]
  have afterPC : (afterAdjust s).rip = base + 53#64 := by
    rw [adjust.2.2.1, pc, BitVec.add_assoc]
    rfl
  have loaded : HasImage base (afterAdjust s).mem := by rw [adjust.2.1]; exact oldCode
  have target : (afterAdjust s).mem.readSize .q (afterAdjust s).regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
    rw [stack, adjust.2.1, memory, return_word entry]
  have canon : canonical ((afterAdjust s).mem.readSize .q (afterAdjust s).regs.rsp) = true :=
    target.symm ▸ entry.returnPC
  have ret := VarintPut.X86_64.return_effect (afterAdjust s) adjust.2.2.2 canon
  have adjustStep : Step base (afterCall s) (afterAdjust s) (base + 49#64, []) := by
    apply atSite (i := 9) oldCode live pc rfl
    change ((afterCall s).rip, []) = _
    rw [pc]
  have retStep : Step base (afterAdjust s) (finalState s)
      (base + 53#64, [(false, s.regs.rsp, 8)]) := by
    apply atSite (i := 10) loaded adjust.2.2.2 afterPC rfl
    change ((afterAdjust s).rip, [(false, (afterAdjust s).regs.rsp, 8)]) = _
    rw [afterPC, stack]
  rw [leaf_trace entry] at ran
  refine ⟨append ran (.next adjustStep (.next retStep (.done _))), ret.1.trans target,
    ?_, ret.2.2.2, ?_, ret.2.1.trans (adjust.2.1.trans memory)⟩
  · change (step ⟨.ret, 1⟩ (afterAdjust s)).regs.rsp = _
    rw [ret.2.2.1]
    change (afterAdjust s).regs.rsp + 8#64 = _
    rw [stack]
  · change (step ⟨.ret, 1⟩ (afterAdjust s)).regs.rax = _
    rw [ret.2.2.1, adjust.1]
    exact zero

end Libp2p.StreamHandle.X86_64
