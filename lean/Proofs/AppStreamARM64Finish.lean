import Proofs.AppStreamARM64Filter
import Proofs.StreamARM64Return

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader.ARM64.Memory (Agree)
open Slot.ARM64 (x4 x5)
open Handle.ARM64 (store write)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 300000

def stored (base : Val) (p : State) (out value : Val) : State :=
  { p with mem := p.mem.write64 out value, pc := site base 16 }

def zeroStatus (base : Val) (p : State) : State :=
  { p with regs := p.regs.write 0#5 0, pc := site base 17 }

def restoreFrame (base : Val) (s p : State) : State :=
  { p with
    sp := s.sp
    regs := (p.regs.write 29#5 (s.readReg64 .x29)).write 30#5 (s.readReg64 .lr)
    pc := site base 18 }

omit placement streamPlacement in
theorem moveZero (p : Program) (s : State) (r : Reg) :
    p.evalInst (.moveWide .W64 .MOVZ r 0 0) s = write s r 0 := by
  simp [Program.evalInst, execInstWithSvc, execMoveWide, write, State.writeReg]

theorem noMatch {base : Val} {p : State} (image : HasImage base p.mem)
    (running : p.status = .Running) (pc : p.pc = site base 14) :
    Step base p ({ p with regs := p.regs.write 5#5 0, pc := site base 15 }) (site base 14, []) := by
  have obs : observed p instructions[14]! = (site base 14, []) := by
    change (p.pc, []) = _
    rw [pc]
  refine setupRetire 14 image running pc (quietGrant (congrArg Prod.snd obs) rfl) ?_ obs
  change (program base).evalInst (.moveWide .W64 .MOVZ x5 0 0) p = _
  rw [moveZero]
  change { p with regs := p.regs.write 5#5 0, pc := p.pc + 4#64 } = _
  rw [pc, nextSite]

theorem storeResult {base out value : Val} {p : State} (image : HasImage base p.mem)
    (running : p.status = .Running) (pc : p.pc = site base 15)
    (outputPtr : p.readReg64 x4 = out) (resultWord : p.readReg64 x5 = value)
    (grant : p.mem.canWrite out 8 = true) :
    Step base p (stored base p out value) (site base 15, [(out, 8, true)]) := by
  have obs : observed p instructions[15]! = (site base 15, [(out, 8, true)]) := by
    change (p.pc, [(p.readReg64 x4 + 0#64, 8, true)]) = _
    rw [BitVec.add_zero, pc, outputPtr]
  refine setupRetire 15 image running pc
    ⟨oneAccess (congrArg Prod.snd obs) grant, fun h => nomatch h⟩ ?_ obs
  change (program base).evalInst (.str .X64 x5 (.Offset x4 0)) p = _
  rw [outputWrite _ _ (by rw [outputPtr]; exact grant), outputPtr, resultWord, store]
  change { p with mem := p.mem.write64 out value, pc := p.pc + 4#64 } = _
  rw [pc, nextSite]
  rfl

theorem zeroReturnStatus {base : Val} {p : State} (image : HasImage base p.mem)
    (running : p.status = .Running) (pc : p.pc = site base 16) :
    Step base p (zeroStatus base p) (site base 16, []) := by
  have obs : observed p instructions[16]! = (site base 16, []) := by
    change (p.pc, []) = _
    rw [pc]
  refine setupRetire 16 image running pc (quietGrant (congrArg Prod.snd obs) rfl) ?_ obs
  change (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) p = _
  rw [moveZero]
  change { p with regs := p.regs.write 0#5 0, pc := p.pc + 4#64 } = _
  rw [pc, nextSite]
  rfl

theorem restoreFrameStep {base : Val} {s p : State} (image : HasImage base p.mem)
    (running : p.status = .Running) (pc : p.pc = site base 17)
    (stack : p.sp = frame s) (aligned : p.spAligned = true)
    (can0 : p.mem.canRead (frame s) 8 = true) (can1 : p.mem.canRead (frame s + 8#64) 8 = true)
    (word0 : p.mem.read64 (frame s) = s.readReg64 .x29)
    (word1 : p.mem.read64 (frame s + 8#64) = s.readReg64 .lr) :
    Step base p (restoreFrame base s p) (site base 17, [(frame s, 8, false), (frame s + 8, 8, false)]) := by
  have obs : observed p instructions[17]! = (site base 17, [(frame s, 8, false), (frame s + 8, 8, false)]) := by
    change (p.pc, [(p.sp, 8, false), (p.sp + 8, 8, false)]) = _
    rw [pc, stack]
  refine setupRetire 17 image running pc ⟨?_, fun _ => aligned⟩ ?_ obs
  · intro a n w member
    change (a, n, w) ∈ (observed p instructions[17]!).2 at member
    rw [congrArg Prod.snd obs] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact can0
    · exact can1
  · have same : (program base).evalInst instructions[17]! p =
        (Stream.ARM64.program base).evalInst Stream.ARM64.instructions[11]! p := by
      have here : instructions[17]! = .ldp .W64 false .x29 .lr (.PostIndex .sp 48) := rfl
      have there : Stream.ARM64.instructions[11]! = .ldp .W64 false .x29 .lr (.PostIndex .sp 48) := rfl
      simp only [here, there, Program.evalInst, program, Stream.ARM64.program, Program.ofWords]
    change (program base).evalInst instructions[17]! p = _
    rw [same, Stream.ARM64.restore_return base p aligned (by rw [stack]; exact can0)
      (by rw [stack]; exact can1)]
    have link : p.mem.read64 (frame s + 8) = s.readReg64 .lr := word1
    rw [stack, word0, link]
    have restored : frame s + 48 = s.sp := by
      change (s.sp + -48#64) + 48 = s.sp
      rw [BitVec.add_assoc]
      have sums : -48#64 + 48 = 0 := by decide
      rw [sums]
      exact BitVec.add_zero _
    rw [restored]
    change { p with
      sp := s.sp
      regs := (p.regs.write 29#5 (s.readReg64 .x29)).write 30#5 (s.readReg64 .lr)
      pc := p.pc + 4#64 } = _
    rw [pc, nextSite]
    rfl

theorem returnStep {base : Val} {p : State} (image : HasImage base p.mem)
    (running : p.status = .Running) (pc : p.pc = site base 18) :
    Step base p (p.setPC (p.readReg64 .lr)) (site base 18, []) := by
  have obs : observed p instructions[18]! = (site base 18, []) := by
    change (p.pc, []) = _
    rw [pc]
  exact setupRetire 18 image running pc (quietGrant (congrArg Prod.snd obs) rfl) rfl obs

end Libp2p.AppStream.ARM64
