import Models.GSAnnounceARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GSAnnounce.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i

def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp - 128) 0 ∧ write (s.sp - 128) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 40
  | 4 => read (r64 s .x1) 8 8
  | 5 => read (r64 s .x1) 0 8
  | 7 => s.spAligned = true ∧ write s.sp 88
  | 8 => s.spAligned = true ∧ read s.sp 16 8
  | 12 => s.spAligned = true ∧ write s.sp 24
  | 13 => s.spAligned = true ∧ write s.sp 32
  | 14 => read (r64 s .x1) 16 8
  | 15 => s.spAligned = true ∧ write s.sp 96
  | 16 => read (r64 s .x1) 24 8
  | 17 => s.spAligned = true ∧ write s.sp 104
  | 18 => read (r64 s .x1) 32 8
  | 19 => s.spAligned = true ∧ write s.sp 112
  | 20 => read (r64 s .x1) 40 8
  | 21 => s.spAligned = true ∧ write s.sp 120
  | 22 | 27 => s.spAligned = true
  | 24 => s.spAligned = true ∧ read s.sp 48 8
  | 26 => s.spAligned = true ∧ read s.sp 16 8
  | 29 => s.spAligned = true ∧ read s.sp 24 8
  | 30 => s.spAligned = true ∧ read s.sp 32 8
  | 31 => s.spAligned = true ∧ read s.sp 40 8
  | 34 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 128
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 40 .x1
  | 4 => load .x4 (r64 s .x1) 8
  | 5 => load .x2 (r64 s .x1) 0
  | 6 => if (r64 s .x4 == 0) then s.setPC (base+132) else s.setPC next
  | 7 => store s.sp 88 .x2
  | 8 => load .x0 s.sp 16
  | 9 => write .x0 (r64 s .x0 + r64 s .x2)
  | 10 => write .x2 (r64 s .x2+184)
  | 11 => write .x4 (r64 s .x4-1)
  | 12 => store s.sp 24 .x2
  | 13 => store s.sp 32 .x4
  | 14 => load .x3 (r64 s .x1) 16
  | 15 => store s.sp 96 .x3
  | 16 => load .x3 (r64 s .x1) 24
  | 17 => store s.sp 104 .x3
  | 18 => load .x3 (r64 s .x1) 32
  | 19 => store s.sp 112 .x3
  | 20 => load .x3 (r64 s .x1) 40
  | 21 => store s.sp 120 .x3
  | 22 => write .x1 (s.sp+48)
  | 23 => (s.writeReg64 .lr next).setPC (base-8848)
  | 24 => load .x3 s.sp 48
  | 25 => if (r64 s .x3 == 0) then s.setPC (base+116) else s.setPC next
  | 26 => load .x0 s.sp 16
  | 27 => write .x1 (s.sp+48)
  | 28 => (s.writeReg64 .lr next).setPC (base-4016)
  | 29 => load .x2 s.sp 24
  | 30 => load .x4 s.sp 32
  | 31 => load .x1 s.sp 40
  | 32 => s.setPC (base+24)
  | 33 => write .x0 0
  | 34 =>
    let restored := (s.writeReg64 .sp (address s.sp 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 35 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 36 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (2#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try rfl
  all_goals try bv_omega

end Libp2p.GSAnnounce.ARM64
