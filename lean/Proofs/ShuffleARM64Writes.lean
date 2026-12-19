import Proofs.RandomBlockARM64Equal

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

theorem writePermission (m : Memory) (w : MemWidth) (a v p : BitVec 64) (n : Nat)
    (h : m.canWrite p n = true) : (m.writeSized w a v).canWrite p n = true := by
  cases w <;> simp only [Memory.writeSized,Memory.write16, canWrite_write8,
    canWrite_write32,canWrite_write64] <;> exact h

theorem regMem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by cases r <;> rfl

theorem anyRegMem (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by cases w <;> simp [State.writeReg]

set_option maxHeartbeats 4000000 in
theorem afterInstruction (instruction : Instr)
    (allowed : permittedInstruction instruction = true) (s : State)
    (p : BitVec 64) (n : Nat) (h : s.mem.canWrite p n = true) :
    (execInstWithSvc noSyscalls instruction s).mem.canWrite p n = true := by
  cases instruction <;> simp only [permittedInstruction, Bool.false_eq_true] at allowed
  all_goals simp only [execInstWithSvc, execLdr, execStr, execLdp, execStp, execAddSubImm,
    execLogicalImm, execMoveWide, execBitfield, execLogicalShift, execAddSubShift,
    execAddSubExt, execDataProc1]
  all_goals repeat' split
  all_goals try simp only [mem_advance, mem_set_pc, mem_set_mem, mem_set_pstate,
    locality_mem_status,regMem,anyRegMem]
  all_goals repeat' apply writePermission
  all_goals exact h

theorem afterWords (code : List (BitVec 32)) (s out : State)
    (permit : PermittedWords code) (ran : runWords code s = some out)
    (p : BitVec 64) (n : Nat) (h : s.mem.canWrite p n = true) :
    out.mem.canWrite p n = true := by
  induction code generalizing s with
  | nil => exact Option.some.inj ran ▸ h
  | cons w l ih =>
    cases dec : decode w with
    | none => simp [runWords,dec] at ran
    | some i =>
      rw [runWords,dec] at ran
      exact ih _ permit.tail ran (afterInstruction i (permit w (by simp) i dec) _ p n h)

end Libp2p.Shuffle.ARM64
