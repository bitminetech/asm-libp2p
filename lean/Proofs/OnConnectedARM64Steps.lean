import Models.OnConnectedARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnConnected.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x2) 16 8
  | 2 => read (r64 s .x0) 1304 8
  | 6 => read (r64 s .x0) 1296 8
  | 9 => read (r64 s .x0) 0 8
  | 14 => read (r64 s .x0) 8 8
  | 16 => read (r64 s .x0) 152 8
  | 20 => write (r64 s .x0) 0
  | 22 => write (r64 s .x0) 8
  | 24 => write (r64 s .x0) 152
  | 25 => write (r64 s .x0) 1624
  | 32 => s.mem.canRead (r64 s .x1 + r64 s .x2) 1 = true
  | 33 => s.mem.canWrite (r64 s .x5 + r64 s .x2) 1 = true
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => load .x4 (r64 s .x2) 16
  | 1 => write .x5 (Slot.low32 (r64 s .x4))
  | 2 => load .x6 (r64 s .x0) 1304
  | 3 => flags (AddWithCarry64 (r64 s .x5) (~~~(r64 s .x6)) true).2
  | 4 => if s.pstate.c then s.setPC (base+152) else s.setPC next
  | 5 => write .x6 1680
  | 6 => load .x8 (r64 s .x0) 1296
  | 7 => write .x5 (r64 s .x8 + r64 s .x5 * r64 s .x6)
  | 8 => write .x0 (r64 s .x0 + r64 s .x5)
  | 9 => load .x6 (r64 s .x0) 0
  | 10 => write .x4 (Slot.high32 (r64 s .x4))
  | 11 => write .x4 (r64 s .x4 ||| 4294967296)
  | 12 => flags (AddWithCarry64 (r64 s .x6) (~~~(r64 s .x4)) true).2
  | 13 => if !s.pstate.z then s.setPC (base+152) else s.setPC next
  | 14 => load .x7 (r64 s .x0) 8
  | 15 => if (r64 s .x7).getLsbD 10 then s.setPC (base+152) else s.setPC next
  | 16 => load .x5 (r64 s .x0) 152
  | 17 => flags (AddWithCarry64 (r64 s .x5) (~~~740) true).2
  | 18 => if s.pstate.c && !s.pstate.z then s.setPC (base+144) else s.setPC next
  | 19 => write .x6 (r64 s .x6 ||| 8589934592)
  | 20 => store (r64 s .x0) 0 .x6
  | 21 => write .x7 (r64 s .x7 ||| 16)
  | 22 => store (r64 s .x0) 8 .x7
  | 23 => write .x7 (r64 s .x5 + 28)
  | 24 => store (r64 s .x0) 152 .x7
  | 25 => store (r64 s .x0) 1624 .x7
  | 26 => write .x4 (r64 s .x0 + 160)
  | 27 => write .x5 (r64 s .x4 + r64 s .x5)
  | 28 => write .x3 28
  | 29 => write .x2 0
  | 30 => flags (AddWithCarry64 (r64 s .x2) (~~~(r64 s .x3)) true).2
  | 31 => if s.pstate.z then s.setPC (base+152) else s.setPC next
  | 32 => write .x6 ((s.mem.read8 (r64 s .x1 + r64 s .x2)).zeroExtend 64)
  | 33 => (s.setMem (s.mem.write8 (r64 s .x5 + r64 s .x2) ((r64 s .x6).truncate 8))).setPC next
  | 34 => write .x2 (r64 s .x2 + 1)
  | 35 => s.setPC (base+120)
  | 36 => write .x0 1
  | 37 => s.setPC (r64 s .lr)
  | 38 => write .x0 0
  | 39 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 40 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, Slot.low32, Slot.high32, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (128#64).msb = false by decide]
  all_goals try rfl
  all_goals try bv_omega

end Libp2p.OnConnected.ARM64
