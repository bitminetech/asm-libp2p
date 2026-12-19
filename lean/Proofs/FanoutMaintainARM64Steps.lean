import Models.FanoutMaintainARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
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
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 5 => read (r64 s .x2) 0 8
  | 6 => read (r64 s .x2) 48 8
  | 7 => s.spAligned = true ∧ write s.sp 64 ∧ write s.sp 72
  | 8 => read (r64 s .x2) 40 8
  | 9 => read (r64 s .x4) 304 8
  | 11 => read (r64 s .x2) 56 8
  | 14 => write (r64 s .x2) 0
  | 15 => s.spAligned = true ∧ write s.sp 72
  | 16 => read (r64 s .x4) 8 8
  | 17 => read (r64 s .x4) 312 8
  | 19 => read (r64 s .x4) 288 8
  | 22 => write (r64 s .x4) 0
  | 25 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 26 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 27 => s.spAligned = true ∧ read s.sp 48 8
  | 28 => read (r64 s .x2) 0 8
  | 29 => write (r64 s .x4) 296
  | 30 => read (r64 s .x2) 8 8
  | 31 => s.spAligned = true ∧ read s.sp 64 8
  | 34 => read (r64 s .x8) 0 8
  | 36 => write (r64 s .x8) 0
  | 43 => s.mem.canRead (r64 s .x3 + (r64 s .x7 <<< 2)) 4 = true
  | 45 => read (r64 s .x8) 0 8
  | 47 => write (r64 s .x8) 0
  | 50 => s.spAligned = true ∧ read s.sp 72 8
  | 54 => s.spAligned = true ∧ write s.sp 72
  | 55 => s.spAligned = true ∧ read s.sp 64 8
  | 56 => write (r64 s .x2) 0
  | 58 => write (r64 s .x2) 16 ∧ write (r64 s .x2) 24
  | 60 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 61 => read (r64 s .x1) 0 8
  | 62 => s.spAligned = true ∧ write s.sp 80 ∧ write s.sp 88
  | 64 => s.spAligned = true ∧ read s.sp 56 8
  | 66 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 67 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 68 => s.spAligned = true ∧ read s.sp 48 8
  | 69 => s.spAligned = true ∧ read s.sp 72 8
  | 70 => s.spAligned = true ∧ read s.sp 88 8
  | 74 => read (r64 s .x4) 296 8
  | 76 => write (r64 s .x4) 296
  | 77 => read (r64 s .x2) 8 8
  | 81 => s.mem.canRead (r64 s .x3 + (r64 s .x7 <<< 2)) 4 = true
  | 83 => read (r64 s .x8) 0 8
  | 85 => write (r64 s .x8) 0
  | 89 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 3 => (s.setMem (pair s.sp 32 .x2 .x3)).setPC next
  | 4 => (s.setMem (pair s.sp 48 .x4 .x5)).setPC next
  | 5 => load .x6 (r64 s .x2) 0
  | 6 => load .x7 (r64 s .x2) 48
  | 7 => (s.setMem (pair s.sp 64 .x6 .x7)).setPC next
  | 8 => load .x6 (r64 s .x2) 40
  | 9 => load .x7 (r64 s .x4) 304
  | 10 => write .x6 ((r64 s .x6) - (r64 s .x7))
  | 11 => load .x7 (r64 s .x2) 56
  | 12 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x6))).setPC next
  | 13 => if s.pstate.c then s.setPC (base+96) else s.setPC next
  | 14 => store (r64 s .x2) 0 .xzr
  | 15 => store s.sp 72 .xzr
  | 16 => load .x6 (r64 s .x4) 8
  | 17 => load .x7 (r64 s .x4) 312
  | 18 => write .x6 ((r64 s .x6) ||| (r64 s .x7))
  | 19 => load .x7 (r64 s .x4) 288
  | 20 => write .x6 ((r64 s .x6) ||| (r64 s .x7))
  | 21 => if (r64 s .x6) ≠ 0 then s.setPC (base+100) else s.setPC next
  | 22 => store (r64 s .x4) 0 .xzr
  | 23 => s.setPC (base+100)
  | 24 => (s.writeReg64 .lr next).setPC (base-7264)
  | 25 => (s.writeReg64 .x0 (s.mem.read64 (address s.sp 16))).writeReg64 .x1
      (s.mem.read64 (address s.sp 24)) |>.setPC next
  | 26 => (s.writeReg64 .x2 (s.mem.read64 (address s.sp 32))).writeReg64 .x3
      (s.mem.read64 (address s.sp 40)) |>.setPC next
  | 27 => load .x4 s.sp 48
  | 28 => load .x5 (r64 s .x2) 0
  | 29 => store (r64 s .x4) 296 .x5
  | 30 => load .x6 (r64 s .x2) 8
  | 31 => load .x7 s.sp 64
  | 32 => write .x8 (r64 s .x1)
  | 33 => if (r64 s .x7) = 0 then s.setPC (base+160) else s.setPC next
  | 34 => load .x9 (r64 s .x8) 0
  | 35 => write .x9 ((r64 s .x9) &&& 18446744073709551611)
  | 36 => store (r64 s .x8) 0 .x9
  | 37 => write .x8 ((r64 s .x8) + (r64 s .x6))
  | 38 => write .x7 ((r64 s .x7) - 1)
  | 39 => s.setPC (base+132)
  | 40 => write .x7 (0)
  | 41 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next
  | 42 => if s.pstate.c then s.setPC (base+200) else s.setPC next
  | 43 => write .x8 ((s.mem.read32 (r64 s .x3 + (r64 s .x7 <<< 2))).setWidth 64)
  | 44 => write .x8 (r64 s .x1 + (r64 s .x8 * r64 s .x6))
  | 45 => load .x9 (r64 s .x8) 0
  | 46 => write .x9 ((r64 s .x9) ||| 4)
  | 47 => store (r64 s .x8) 0 .x9
  | 48 => write .x7 ((r64 s .x7) + 1)
  | 49 => s.setPC (base+164)
  | 50 => load .x6 s.sp 72
  | 51 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next
  | 52 => if s.pstate.c then s.setPC (base+352) else s.setPC next
  | 53 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 54 => store s.sp 72 .x6
  | 55 => load .x6 s.sp 64
  | 56 => store (r64 s .x2) 0 .x6
  | 57 => write .x6 (4)
  | 58 => (s.setMem (pair (r64 s .x2) 16 .xzr .x6)).setPC next
  | 59 => (s.writeReg64 .lr next).setPC (base-7264)
  | 60 => (s.writeReg64 .x1 (s.mem.read64 (address s.sp 32))).writeReg64 .x0
      (s.mem.read64 (address s.sp 40)) |>.setPC next
  | 61 => load .x3 (r64 s .x1) 0
  | 62 => (s.setMem (pair s.sp 80 .xzr .x3)).setPC next
  | 63 => write .x1 (s.sp + 80)
  | 64 => load .x2 s.sp 56
  | 65 => (s.writeReg64 .lr next).setPC (base-63664)
  | 66 => (s.writeReg64 .x0 (s.mem.read64 (address s.sp 16))).writeReg64 .x1
      (s.mem.read64 (address s.sp 24)) |>.setPC next
  | 67 => (s.writeReg64 .x2 (s.mem.read64 (address s.sp 32))).writeReg64 .x3
      (s.mem.read64 (address s.sp 40)) |>.setPC next
  | 68 => load .x4 s.sp 48
  | 69 => load .x5 s.sp 72
  | 70 => load .x6 s.sp 88
  | 71 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 72 => if s.pstate.c then s.setPC (base+296) else s.setPC next
  | 73 => write .x5 (r64 s .x6)
  | 74 => load .x6 (r64 s .x4) 296
  | 75 => write .x6 ((r64 s .x6) + (r64 s .x5))
  | 76 => store (r64 s .x4) 296 .x6
  | 77 => load .x6 (r64 s .x2) 8
  | 78 => write .x7 (0)
  | 79 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next
  | 80 => if s.pstate.c then s.setPC (base+352) else s.setPC next
  | 81 => write .x8 ((s.mem.read32 (r64 s .x3 + (r64 s .x7 <<< 2))).setWidth 64)
  | 82 => write .x8 (r64 s .x1 + (r64 s .x8 * r64 s .x6))
  | 83 => load .x9 (r64 s .x8) 0
  | 84 => write .x9 ((r64 s .x9) ||| 4)
  | 85 => store (r64 s .x8) 0 .x9
  | 86 => write .x7 ((r64 s .x7) + 1)
  | 87 => s.setPC (base+316)
  | 88 => write .x0 (0)
  | 89 =>
    let restored := (s.writeReg64 .sp (address s.sp 96)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 90 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 91 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      VarintLength.ARM64.compareFlags,State.writeReg32,pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (2#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try rfl
  all_goals first | (intro bad; simp_all [BitVec.add_comm]) | bv_omega

end Libp2p.FanoutMaintain.ARM64
