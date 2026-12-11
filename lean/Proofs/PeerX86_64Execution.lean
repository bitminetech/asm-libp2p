import Proofs.PeerX86_64Select

namespace Libp2p.Peer.X86_64

open X86
open MplexHeader (Disjoint Span)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

def storeResult (t : Cpu) : Cpu :=
  (t.writeMem .q t.regs.rdx t.regs.rax).setRip (t.rip + 3)

set_option linter.unusedSimpArgs false in
omit placement in
theorem store_result (t : Cpu) (live : t.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ t = storeResult t := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, storeResult]

def afterGate (s : Cpu) (g : Geometry) : Cpu := gate (afterCall s g)
def afterLoad (s : Cpu) (g : Geometry) : Cpu := loadFinish (afterGate s g) .rdx 64
def afterStore (s : Cpu) (g : Geometry) : Cpu := storeResult (afterLoad s g)
def afterZero (s : Cpu) (g : Geometry) : Cpu := zeroFinish (afterStore s g) .rax
def afterAdjust (s : Cpu) (g : Geometry) : Cpu := step instructions[23]! (afterZero s g)
def finalState (s : Cpu) (g : Geometry) : Cpu := step instructions[24]! (afterAdjust s g)

omit placement in
theorem return_agree {base : Val} {s : Cpu} {g : Geometry} {p : Val} {n : Nat}
    (frameSeparate : Disjoint p n (privateStack s) 104)
    (outputSeparate : Disjoint p n s.regs.rdx 8) :
    Agree (returnMemory base s g) s.mem p n :=
  Agree.writeWord (leaf_agree frameSeparate) outputSeparate

set_option maxHeartbeats 1500000 in
theorem return_word {base : Val} {s : Cpu} {g : Geometry}
    (e : Entry base s extent g) :
    (returnMemory base s g).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have h : Agree (returnMemory base s g) (leafMemory base s g) s.regs.rsp 8 :=
    Agree.writeWord (fun _ _ => rfl) (fun a h b =>
      e.outputFrame a b (slot_in_frame s 4 a ((slot4 s).symm ▸ h)))
  calc
    _ = (leafMemory base s g).readSize .q s.regs.rsp :=
      Mem.readN_congr (returnMemory base s g) (leafMemory base s g) s.regs.rsp 8
        (fun i hi => h _ ⟨i, hi, rfl⟩)
    _ = (leafMemory base s g).readSize .q (slot s 4) :=
      congrArg (fun a => (leafMemory base s g).readSize .q a) (slot4 s).symm
    _ = _ := cached base s g 4 (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem wrapper_suffix {base : Val} {s : Cpu} {g : Geometry} (e : Entry base s extent g) :
    Retires base (returnTrace base s g) (afterCall s g) (finalState s g) ∧
      (finalState s g).rip = s.mem.readSize .q s.regs.rsp ∧
      (finalState s g).regs.rsp = s.regs.rsp + 8#64 ∧ (finalState s g).ms = none ∧
      (finalState s g).regs.rax = 0 ∧ (finalState s g).mem = returnMemory base s g := by
  obtain ⟨_, callPC, callSP, callLive, _, callMem⟩ := called e
  obtain ⟨gateRun, gatePC, gateSP, gateReg, live, gateMem⟩ :=
    gate_steps (t := afterCall s g) e callPC callSP callLive callMem
  change (afterGate s g).rip = _ at gatePC
  change (afterGate s g).regs.rsp = _ at gateSP
  change (afterGate s g).regs.rax = _ at gateReg
  change (afterGate s g).ms = _ at live
  change (afterGate s g).mem = _ at gateMem
  have address : (afterGate s g).regs.rsp + 64#64 = slot s 6 := by
    rw [gateSP, frame_offset s 64]; rfl
  have dst : (afterLoad s g).regs.rdx = s.regs.rdx := by
    change (afterGate s g).mem.readSize .q ((afterGate s g).regs.rsp + 64#64) = _
    rw [address, gateMem, cached base s g 6 (by decide)]
    rfl
  have loadPC : (afterLoad s g).rip = base + 98#64 := by
    change (afterGate s g).rip + 5#64 = _
    rw [gatePC, BitVec.add_assoc]; rfl
  have storePC : (afterStore s g).rip = base + 101#64 := by
    change (afterLoad s g).rip + 3#64 = _
    rw [loadPC, BitVec.add_assoc]; rfl
  have zeroPC : (afterZero s g).rip = base + 103#64 := by
    change (afterStore s g).rip + 2#64 = _
    rw [storePC, BitVec.add_assoc]; rfl
  have oldCode : HasImage base (afterGate s g).mem := gateMem ▸ leaf_loaded e
  have memory : (afterStore s g).mem = returnMemory base s g := by
    change (afterGate s g).mem.writeSize .q (afterLoad s g).regs.rdx (afterGate s g).regs.rax = _
    rw [gateMem, dst, gateReg]
    rfl
  have newCode : HasImage base (afterZero s g).mem := memory ▸
    image_agree (return_agree e.wrapperFrame (fun a text out => e.outputWrapper a out text)) e.wrapper
  have loadStep : Step base (afterGate s g) (afterLoad s g)
      (base + 93#64, [(false, slot s 6, 8)]) := by
    refine atSite 20 oldCode live gatePC (load_finish _ live .rdx 64) ?_
    change ((afterGate s g).rip, [(false, (afterGate s g).regs.rsp + 0#64 + 64#64, 8)]) = _
    rw [gatePC, BitVec.add_zero, address]
  have storeStep : Step base (afterLoad s g) (afterStore s g)
      (base + 98#64, [(true, s.regs.rdx, 8)]) := by
    refine atSite 21 oldCode live loadPC (store_result _ live) ?_
    change ((afterLoad s g).rip, [(true, (afterLoad s g).regs.rdx + 0#64 + 0#64, 8)]) = _
    rw [loadPC, BitVec.add_zero, BitVec.add_zero, dst]
  have zeroStep : Step base (afterStore s g) (afterZero s g) (base + 101#64, []) := by
    refine atSite 22 newCode live storePC (zero_finish (afterStore s g) live .rax) ?_
    change ((afterStore s g).rip, []) = _
    rw [storePC]
  have adjust : (afterAdjust s g).regs = (afterZero s g).regs.set .rsp ((afterZero s g).regs.rsp + 88#64) ∧
      (afterAdjust s g).mem = (afterZero s g).mem ∧
      (afterAdjust s g).rip = (afterZero s g).rip + 4#64 ∧ (afterAdjust s g).ms = none :=
    MplexHeader.X86_64.add_effect (afterZero s g) live .rsp 88
  have stack : (afterAdjust s g).regs.rsp = s.regs.rsp := by
    rw [adjust.1]
    change (afterGate s g).regs.rsp + 88#64 = s.regs.rsp
    rw [gateSP, frame, BitVec.sub_add_cancel]
  have afterPC : (afterAdjust s g).rip = base + 107#64 := by
    rw [adjust.2.2.1, zeroPC, BitVec.add_assoc]; rfl
  have loaded : HasImage base (afterAdjust s g).mem := by rw [adjust.2.1]; exact newCode
  have target : (afterAdjust s g).mem.readSize .q (afterAdjust s g).regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
    rw [stack, adjust.2.1]
    change (afterStore s g).mem.readSize .q s.regs.rsp = _
    rw [memory, return_word e]
  have canon : canonical ((afterAdjust s g).mem.readSize .q (afterAdjust s g).regs.rsp) = true :=
    target.symm ▸ e.returnPC
  have ret := VarintPut.X86_64.return_effect (afterAdjust s g) adjust.2.2.2 canon
  have adjustStep : Step base (afterZero s g) (afterAdjust s g) (base + 103#64, []) := by
    apply atSite (i := 23) newCode live zeroPC rfl
    change ((afterZero s g).rip, []) = _
    rw [zeroPC]
  have retStep : Step base (afterAdjust s g) (finalState s g)
      (base + 107#64, [(false, s.regs.rsp, 8)]) := by
    apply atSite (i := 24) loaded adjust.2.2.2 afterPC rfl
    change ((afterAdjust s g).rip, [(false, (afterAdjust s g).regs.rsp, 8)]) = _
    rw [afterPC, stack]
  refine ⟨?_, ret.1.trans target, ?_, ret.2.2.2, ?_, ret.2.1.trans (adjust.2.1.trans memory)⟩
  · have suffix := Retires.next loadStep (.next storeStep (.next zeroStep (.next adjustStep
        (.next retStep (.done _)))))
    have ran := append gateRun suffix
    simpa only [returnTrace, List.append_assoc] using ran
  · change (step ⟨.ret, 1⟩ (afterAdjust s g)).regs.rsp = _
    rw [ret.2.2.1]
    change (afterAdjust s g).regs.rsp + 8#64 = _
    rw [stack]
  · change (step ⟨.ret, 1⟩ (afterAdjust s g)).regs.rax = _
    rw [ret.2.2.1, adjust.1]
    rfl

theorem serial {base : Val} {s : Cpu} {g : Geometry} (e : Entry base s extent g) :
    Retires base (trace base s g) s (finalState s g) ∧
      (finalState s g).rip = s.mem.readSize .q s.regs.rsp ∧
      (finalState s g).regs.rsp = s.regs.rsp + 8#64 ∧ (finalState s g).ms = none ∧
      (finalState s g).regs.rax = 0 ∧ (finalState s g).mem = returnMemory base s g := by
  obtain ⟨suffix, rest⟩ := wrapper_suffix e
  exact ⟨append (called e).1 suffix, rest⟩

end Libp2p.Peer.X86_64
