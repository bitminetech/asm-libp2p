import Proofs.AppStreamARM64Frame
import Proofs.ShellSizeARM64Steps

namespace Libp2p.AppStream.ARM64

open Arm64
open Slot.ARM64 (x3 x4 x5)
open Handle.ARM64 (load store write)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

variable [placement : Placement]

abbrev x6 : Reg := .gpr 6

theorem quietGrant {s : State} {inst : Instr}
    (empty : (observed s inst).2 = [])
    (align : Stream.ARM64.granted s inst = ((∀ a n w, (a, n, w) ∈ (observed s inst).2 →
      (if w then s.mem.canWrite a n else s.mem.canRead a n) = true) ∧ True)) :
    granted s inst := by
  change Stream.ARM64.granted s inst
  rw [align]
  refine ⟨?_, trivial⟩
  intro a n w member
  rw [empty] at member
  exact (List.not_mem_nil (a := (a, n, w)) member).elim

theorem oneAccess {s : State} {inst : Instr} {p : Val} {w : Bool}
    (ops : (observed s inst).2 = [(p, 8, w)])
    (permit : (if w then s.mem.canWrite p 8 else s.mem.canRead p 8) = true) :
    ∀ a n write, (a, n, write) ∈ (observed s inst).2 →
      (if write then s.mem.canWrite a n else s.mem.canRead a n) = true := by
  intro a n write member
  rw [ops, List.mem_singleton] at member
  cases member
  exact permit

theorem nextSite (base : Val) (i : Nat) : site base i + 4#64 = site base (i + 1) := by
  simp only [site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem pairLoad (p : Program) (s : State) (left right : Reg) (off : Val)
    (aligned : s.spAligned = true)
    (g0 : s.mem.canRead (s.sp + off) 8 = true)
    (g1 : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false left right (.Offset .sp off)) s =
      ((s.writeReg64 left (s.mem.read64 (s.sp + off))).writeReg64 right
        (s.mem.read64 (s.sp + off + 8#64))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, aligned, g0, g1, Memory.readSized, State.readReg64, State.writeReg]

theorem stackLoad (p : Program) (s : State) (r : Reg) (off : Val)
    (aligned : s.spAligned = true) (g : s.mem.canRead (s.sp + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false r (.Offset .sp off)) s = load s r (s.sp + off) := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, aligned, g, Memory.readSized, load, State.readReg64, State.writeReg]

theorem wordLoad (p : Program) (s : State) (r : Reg) (off : Val)
    (g : s.mem.canRead (s.readReg64 x3 + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false r (.Offset x3 off)) s = load s r (s.readReg64 x3 + off) := by
  have grant : s.mem.canRead (s.readReg64 (.gpr 3#5) + off) 8 = true := g
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, load, State.writeReg, x3]

theorem zeroBranch (p : Program) (s : State) (d : Val) :
    p.evalInst (.cbz .W64 false x5 d) s =
      if s.readReg64 x5 = 0 then s.setPC (s.pc + d) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]

theorem addSlot (p : Program) (s : State) :
    p.evalInst (.addSubShift .W64 .ADD x3 x3 x5 .LSL 0) s =
      write s x3 (s.readReg64 x3 + s.readReg64 x5) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, AddWithCarry64,
    State.readReg, State.writeReg, State.readReg64, State.writeReg64, write, shiftVal, shift64]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.add_comm]

theorem kindCompare (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr x6 3 false) s =
      (s.setPState (VarintLength.ARM64.compareFlags (s.readReg64 x6) applicationKind)).advancePC := by
  have shape (t : State) (flags : PState) : (t.writeReg64 .xzr 0).setPState flags = t.setPState flags := by
    cases t
    rfl
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
    VarintLength.ARM64.compareFlags, applicationKind, State.writeReg64]

theorem reportBranch (p : Program) (s : State) (d : Val) :
    p.evalInst (.tbz .W32 true x6 7 d) s =
      if reported (s.readReg64 x6) then s.setPC (s.pc + d) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, reported]

theorem outputWrite (p : Program) (s : State) (grant : s.mem.canWrite (s.readReg64 x4) 8 = true) :
    p.evalInst (.str .X64 x5 (.Offset x4 0)) s = store s (s.readReg64 x4) (s.readReg64 x5) := by
  have allowed : s.mem.canWrite (s.readReg64 (.gpr 4#5)) 8 = true := grant
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, allowed, Memory.writeSized, store, x4]

end Libp2p.AppStream.ARM64
