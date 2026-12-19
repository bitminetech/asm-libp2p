import Models.PeerDownARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.PeerDown.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i

def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp - 96) 0 ∧ write (s.sp - 96) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => read (r64 s .x1) 40 8
  | 5 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 9 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 10 => s.spAligned = true ∧ read s.sp 32 8
  | 14 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 15 => read (r64 s .x2) 16 8
  | 18 => s.spAligned = true ∧ read s.sp 24 8
  | 19 => read (r64 s .x3) 0 8
  | 20 => read (r64 s .x1) 0 8
  | 23 => read (r64 s .x1) 16 8
  | 24 => s.spAligned = true ∧ write (r64 s .x2) 16 ∧ write (r64 s .x2) 24
  | 26 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 27 => s.spAligned = true ∧ write s.sp 64 ∧ write s.sp 72
  | 28 => s.spAligned = true ∧ write s.sp 80 ∧ write s.sp 88
  | 33 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 34 => s.spAligned = true ∧ read s.sp 40 8
  | 36 => write (r64 s .x2) 8
  | 37 => s.spAligned = true ∧ write (r64 s .x2) 80 ∧ write (r64 s .x2) 88
  | 38 => read (r64 s .x0) 920 8
  | 39 => read (r64 s .x0) 984 8
  | 42 => read (r64 s .x1) 8 8
  | 44 => write (r64 s .x2) 152
  | 45 => read (r64 s .x2) 0 8
  | 50 => write (r64 s .x2) 0
  | 52 => s.spAligned = true ∧ read (r64 s .x1) 16 8 ∧ read (r64 s .x1) 24 8
  | 54 => s.spAligned = true ∧ write s.sp 48
  | 59 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 96
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => (s.setMem (pair s.sp 16 .x0 .x1)).setPC next
  | 3 => load .x3 (r64 s .x1) 40
  | 4 => write .x3 ((r64 s .x0) + (r64 s .x3))
  | 5 => (s.setMem (pair s.sp 32 .x2 .x3)).setPC next
  | 6 => (s.writeReg64 .lr next).setPC (base-34160)
  | 7 => write .x4 (80)
  | 8 => write .x5 (8)
  | 9 => (s.setMem (pair s.sp 48 .x4 .x5)).setPC next
  | 10 => load .x0 s.sp 32
  | 11 => write .x1 (s.sp + 48)
  | 12 => (s.writeReg64 .lr next).setPC (base-88544)
  | 13 => if (r64 s .x0) ≠ 0 then s.setPC (base+132) else s.setPC next
  | 14 => (s.writeReg64 .x2 (s.mem.read64 (address s.sp 32))).writeReg64 .x1
      (s.mem.read64 (address s.sp 40)) |>.setPC next
  | 15 => load .x3 (r64 s .x2) 16
  | 16 => write .x2 ((r64 s .x2) + (r64 s .x3))
  | 17 => write .x2 ((r64 s .x2) - 56)
  | 18 => load .x3 s.sp 24
  | 19 => load .x3 (r64 s .x3) 0
  | 20 => load .x4 (r64 s .x1) 0
  | 21 => write .x4 ((r64 s .x4) <<< 32)
  | 22 => write .x4 ((r64 s .x4) + (r64 s .x3))
  | 23 => load .x5 (r64 s .x1) 16
  | 24 => (s.setMem (pair (r64 s .x2) 16 .x4 .x5)).setPC next
  | 25 => write .x3 (48)
  | 26 => (s.setMem (pair s.sp 48 .xzr .x3)).setPC next
  | 27 => (s.setMem (pair s.sp 64 .x3 .xzr)).setPC next
  | 28 => (s.setMem (pair s.sp 80 .xzr .x5)).setPC next
  | 29 => write .x0 (s.sp + 48)
  | 30 => write .x1 ((r64 s .x1) + 24)
  | 31 => write .x2 ((r64 s .x2) + 32)
  | 32 => (s.writeReg64 .lr next).setPC (base-90320)
  | 33 => (s.writeReg64 .x0 (s.mem.read64 (address s.sp 16))).writeReg64 .x1
      (s.mem.read64 (address s.sp 24)) |>.setPC next
  | 34 => load .x2 s.sp 40
  | 35 => write .x3 (-1)
  | 36 => store (r64 s .x2) 8 .x3
  | 37 => (s.setMem (pair (r64 s .x2) 80 .x3 .x3)).setPC next
  | 38 => load .x3 (r64 s .x0) 920
  | 39 => load .x4 (r64 s .x0) 984
  | 40 => if (r64 s .x3) = 0 then s.setPC (base+208) else s.setPC next
  | 41 => if (r64 s .x4) = 0 then s.setPC (base+208) else s.setPC next
  | 42 => load .x3 (r64 s .x1) 8
  | 43 => write .x3 ((r64 s .x3) + (r64 s .x4))
  | 44 => store (r64 s .x2) 152 .x3
  | 45 => load .x3 (r64 s .x2) 0
  | 46 => write .x3 ((r64 s .x3) + 1)
  | 47 => write .x3 ((r64 s .x3) &&& 4294967295)
  | 48 => write .x4 (8589934592)
  | 49 => write .x3 ((r64 s .x3) + (r64 s .x4))
  | 50 => store (r64 s .x2) 0 .x3
  | 51 => s.setPC (base+232)
  | 52 => (s.writeReg64 .x3 (s.mem.read64 (address (r64 s .x1) 16))).writeReg64 .x4
      (s.mem.read64 (address (r64 s .x1) 24)) |>.setPC next
  | 53 => write .x3 ((r64 s .x3) <<< 3)
  | 54 => store s.sp 48 .x3
  | 55 => write .x1 ((r64 s .x0) + (r64 s .x4))
  | 56 => write .x0 (s.sp + 48)
  | 57 => (s.writeReg64 .lr next).setPC (base-57824)
  | 58 => write .x0 (0)
  | 59 =>
    let restored := (s.writeReg64 .sp (address s.sp 96)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 60 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 61 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals first | (intro bad; simp_all [BitVec.add_comm]) | bv_omega

end Libp2p.PeerDown.ARM64
