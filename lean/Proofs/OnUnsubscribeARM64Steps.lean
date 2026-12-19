import Models.OnUnsubscribeARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OnUnsubscribe.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 128) 0 ∧ write (s.sp - 128) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 112
  | 4 => read (r64 s .x0) 16 8
  | 6 => read (r64 s .x1) 1352 8
  | 7 => read (r64 s .x1) 1344 8
  | 11 => read (r64 s .x1) 0 8
  | 13 => read (r64 s .x1) 16 8
  | 20 => s.mem.canRead ((r64 s .x5) + (r64 s .x3)) 1 = true
  | 21 => s.mem.canRead ((r64 s .x2) + (r64 s .x3)) 1 = true
  | 30 => read (r64 s .x1) 8 8
  | 35 => write (r64 s .x1) 8
  | 36 => s.spAligned = true ∧ write s.sp 24
  | 37 => s.spAligned = true ∧ write s.sp 88
  | 38 => s.spAligned = true ∧ read s.sp 16 8
  | 40 => s.spAligned = true ∧ write s.sp 72
  | 41 => read (r64 s .x4) 1328 8
  | 42 => s.spAligned = true ∧ write s.sp 56
  | 43 => read (r64 s .x4) 1336 8
  | 44 => s.spAligned = true ∧ write s.sp 64
  | 45 => read (r64 s .x4) 1352 8
  | 47 => s.spAligned = true ∧ write s.sp 40
  | 48 => read (r64 s .x4) 1360 8
  | 52 => s.spAligned = true ∧ read s.sp 112 8
  | 53 => read (r64 s .x2) 0 8
  | 54 => s.spAligned = true ∧ write s.sp 96
  | 55 => read (r64 s .x4) 840 8
  | 56 => s.spAligned = true ∧ write s.sp 104
  | 59 => read (r64 s .x0) 0 8
  | 62 => s.spAligned = true ∧ write s.sp 32
  | 63 => s.spAligned = true ∧ write s.sp 48
  | 64 => s.spAligned = true ∧ write s.sp 80
  | 65 => s.spAligned = true ∧ read s.sp 16 8
  | 66 => s.spAligned = true
  | 68 => s.spAligned = true ∧ read s.sp 32 8
  | 69 => s.spAligned = true ∧ read s.sp 24 8
  | 70 => s.spAligned = true
  | 71 => s.spAligned = true ∧ read s.sp 16 8
  | 74 => s.spAligned = true ∧ read s.sp 32 8
  | 75 => s.spAligned = true ∧ read s.sp 48 8
  | 76 => s.spAligned = true ∧ read s.sp 80 8
  | 77 => s.spAligned = true ∧ read s.sp 40 8
  | 82 => s.spAligned = true ∧ write s.sp 80
  | 83 => s.spAligned = true ∧ write s.sp 88
  | 84 => s.spAligned = true ∧ write s.sp 96
  | 85 => s.spAligned = true ∧ read s.sp 16 8
  | 86 => s.spAligned = true
  | 88 => s.spAligned = true ∧ read s.sp 24 8
  | 89 => read (r64 s .x0) 8 8
  | 90 => read (r64 s .x0) 312 8
  | 92 => read (r64 s .x0) 288 8
  | 94 => read (r64 s .x0) 296 8
  | 97 => write (r64 s .x0) 0
  | 99 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 2 => store s.sp 16 .x1
  | 3 => store s.sp 112 .x2
  | 4 => load .x4 (r64 s .x0) 16
  | 5 => write .x5 ((r64 s .x0) + 24)
  | 6 => load .x6 (r64 s .x1) 1352
  | 7 => load .x7 (r64 s .x1) 1344
  | 8 => write .x1 ((r64 s .x1) + (r64 s .x7))
  | 9 => write .x0 0
  | 10 => if (r64 s .x6) = 0 then s.setPC (base+392) else s.setPC next
  | 11 => load .x7 (r64 s .x1) 0
  | 12 => if (r64 s .x7) = 0 then s.setPC (base+104) else s.setPC next
  | 13 => load .x7 (r64 s .x1) 16
  | 14 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x4))).setPC next
  | 15 => if !s.pstate.z then s.setPC (base+104) else s.setPC next
  | 16 => write .x2 ((r64 s .x1) + 32)
  | 17 => write .x3 0
  | 18 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) (r64 s .x4))).setPC next
  | 19 => if s.pstate.z then s.setPC (base+120) else s.setPC next
  | 20 => write .x7 ((s.mem.read8 ((r64 s .x5) + (r64 s .x3))).setWidth 64)
  | 21 => write .x8 ((s.mem.read8 ((r64 s .x2) + (r64 s .x3))).setWidth 64)
  | 22 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x8))).setPC next
  | 23 => if !s.pstate.z then s.setPC (base+104) else s.setPC next
  | 24 => write .x3 ((r64 s .x3) + 1)
  | 25 => s.setPC (base+72)
  | 26 => write .x0 ((r64 s .x0) + 1)
  | 27 => write .x1 ((r64 s .x1) + 456)
  | 28 => write .x6 ((r64 s .x6) - 1)
  | 29 => s.setPC (base+40)
  | 30 => load .x7 (r64 s .x1) 8
  | 31 => write .x8 ((r64 s .x7) &&& 1)
  | 32 => if (r64 s .x8) = 0 then s.setPC (base+392) else s.setPC next
  | 33 => write .x7 ((r64 s .x7) &&& 18446744073709551614)
  | 34 => write .x7 ((r64 s .x7) &&& 18446744073709551603)
  | 35 => store (r64 s .x1) 8 .x7
  | 36 => store s.sp 24 .x1
  | 37 => store s.sp 88 .x0
  | 38 => load .x4 s.sp 16
  | 39 => write .x5 ((r64 s .x1) - (r64 s .x4))
  | 40 => store s.sp 72 .x5
  | 41 => load .x5 (r64 s .x4) 1328
  | 42 => store s.sp 56 .x5
  | 43 => load .x5 (r64 s .x4) 1336
  | 44 => store s.sp 64 .x5
  | 45 => load .x6 (r64 s .x4) 1352
  | 46 => write .x6 ((r64 s .x6) <<< 6)
  | 47 => store s.sp 40 .x6
  | 48 => load .x6 (r64 s .x4) 1360
  | 49 => write .x6 ((r64 s .x4) + (r64 s .x6))
  | 50 => write .x0 ((r64 s .x0) <<< 6)
  | 51 => write .x0 ((r64 s .x6) + (r64 s .x0))
  | 52 => load .x2 s.sp 112
  | 53 => load .x6 (r64 s .x2) 0
  | 54 => store s.sp 96 .x6
  | 55 => load .x6 (r64 s .x4) 840
  | 56 => store s.sp 104 .x6
  | 57 => write .x3 0
  | 58 => if (r64 s .x5) = 0 then s.setPC (base+328) else s.setPC next
  | 59 => load .x6 (r64 s .x0) 0
  | 60 => write .x6 ((r64 s .x6) &&& 2)
  | 61 => if (r64 s .x6) = 0 then s.setPC (base+308) else s.setPC next
  | 62 => store s.sp 32 .x0
  | 63 => store s.sp 48 .x5
  | 64 => store s.sp 80 .x3
  | 65 => load .x0 s.sp 16
  | 66 => write .x1 (s.sp + 80)
  | 67 => (s.writeReg64 .lr next).setPC (base-30160)
  | 68 => load .x0 s.sp 32
  | 69 => load .x1 s.sp 24
  | 70 => write .x2 (s.sp + 96)
  | 71 => load .x3 s.sp 16
  | 72 => write .x3 ((r64 s .x3) + 920)
  | 73 => (s.writeReg64 .lr next).setPC (base-27184)
  | 74 => load .x0 s.sp 32
  | 75 => load .x5 s.sp 48
  | 76 => load .x3 s.sp 80
  | 77 => load .x6 s.sp 40
  | 78 => write .x0 ((r64 s .x0) + (r64 s .x6))
  | 79 => write .x5 ((r64 s .x5) - 1)
  | 80 => write .x3 ((r64 s .x3) + 1)
  | 81 => s.setPC (base+232)
  | 82 => store s.sp 80 .xzr
  | 83 => store s.sp 88 .xzr
  | 84 => store s.sp 96 .xzr
  | 85 => load .x0 s.sp 16
  | 86 => write .x1 (s.sp + 56)
  | 87 => (s.writeReg64 .lr next).setPC (base-34384)
  | 88 => load .x0 s.sp 24
  | 89 => load .x1 (r64 s .x0) 8
  | 90 => load .x2 (r64 s .x0) 312
  | 91 => write .x1 ((r64 s .x1) ||| (r64 s .x2))
  | 92 => load .x2 (r64 s .x0) 288
  | 93 => write .x1 ((r64 s .x1) ||| (r64 s .x2))
  | 94 => load .x2 (r64 s .x0) 296
  | 95 => write .x1 ((r64 s .x1) ||| (r64 s .x2))
  | 96 => if (r64 s .x1) ≠ 0 then s.setPC (base+392) else s.setPC next
  | 97 => store (r64 s .x0) 0 .xzr
  | 98 => write .x0 0
  | 99 =>
    let restored := (s.writeReg64 .sp (address s.sp 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 100 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 101 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.OnUnsubscribe.ARM64
