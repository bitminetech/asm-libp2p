import Models.FanoutListARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.FanoutList.ARM64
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
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 5 => read (r64 s .x2) 0 8
  | 6 => read (r64 s .x2) 16 8
  | 7 => s.spAligned = true ∧ write s.sp 64 ∧ write s.sp 72
  | 8 => read (r64 s .x2) 40 8
  | 9 => write (r64 s .x4) 304
  | 10 => read (r64 s .x4) 296 8
  | 12 => write (r64 s .x2) 16
  | 14 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 15 => read (r64 s .x1) 0 8
  | 16 => s.spAligned = true ∧ write s.sp 80 ∧ write s.sp 88
  | 18 => s.spAligned = true ∧ read s.sp 56 8
  | 20 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 21 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 22 => s.spAligned = true ∧ read s.sp 48 8
  | 23 => s.spAligned = true ∧ read s.sp 72 8
  | 24 => s.spAligned = true ∧ read s.sp 88 8
  | 28 => write (r64 s .x4) 296
  | 29 => read (r64 s .x2) 8 8
  | 33 => s.mem.canRead (r64 s .x3 + (r64 s .x7 <<< 2)) 4 = true
  | 35 => read (r64 s .x8) 0 8
  | 37 => write (r64 s .x8) 0
  | 40 => s.spAligned = true ∧ read s.sp 64 8
  | 41 => write (r64 s .x2) 0
  | 43 => write (r64 s .x2) 16
  | 45 => write (r64 s .x2) 32
  | 47 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 6 => load .x7 (r64 s .x2) 16
  | 7 => (s.setMem (pair s.sp 64 .x6 .x7)).setPC next
  | 8 => load .x6 (r64 s .x2) 40
  | 9 => store (r64 s .x4) 304 .x6
  | 10 => load .x6 (r64 s .x4) 296
  | 11 => if (r64 s .x6) ≠ 0 then s.setPC (base+160) else s.setPC next
  | 12 => store (r64 s .x2) 16 .xzr
  | 13 => (s.writeReg64 .lr next).setPC (base-3184)
  | 14 => (s.writeReg64 .x1 (s.mem.read64 (address s.sp 32))).writeReg64 .x0
      (s.mem.read64 (address s.sp 40)) |>.setPC next
  | 15 => load .x3 (r64 s .x1) 0
  | 16 => (s.setMem (pair s.sp 80 .xzr .x3)).setPC next
  | 17 => write .x1 (s.sp + 80)
  | 18 => load .x2 s.sp 56
  | 19 => (s.writeReg64 .lr next).setPC (base-59584)
  | 20 => (s.writeReg64 .x0 (s.mem.read64 (address s.sp 16))).writeReg64 .x1
      (s.mem.read64 (address s.sp 24)) |>.setPC next
  | 21 => (s.writeReg64 .x2 (s.mem.read64 (address s.sp 32))).writeReg64 .x3
      (s.mem.read64 (address s.sp 40)) |>.setPC next
  | 22 => load .x4 s.sp 48
  | 23 => load .x5 s.sp 72
  | 24 => load .x6 s.sp 88
  | 25 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 26 => if s.pstate.c then s.setPC (base+112) else s.setPC next
  | 27 => write .x5 (r64 s .x6)
  | 28 => store (r64 s .x4) 296 .x5
  | 29 => load .x6 (r64 s .x2) 8
  | 30 => write .x7 (0)
  | 31 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next
  | 32 => if s.pstate.c then s.setPC (base+160) else s.setPC next
  | 33 => write .x8 ((s.mem.read32 (r64 s .x3 + (r64 s .x7 <<< 2))).setWidth 64)
  | 34 => write .x8 (r64 s .x1 + (r64 s .x8 * r64 s .x6))
  | 35 => load .x9 (r64 s .x8) 0
  | 36 => write .x9 ((r64 s .x9) ||| 4)
  | 37 => store (r64 s .x8) 0 .x9
  | 38 => write .x7 ((r64 s .x7) + 1)
  | 39 => s.setPC (base+124)
  | 40 => load .x4 s.sp 64
  | 41 => store (r64 s .x2) 0 .x4
  | 42 => write .x4 (4)
  | 43 => store (r64 s .x2) 16 .x4
  | 44 => write .x4 (-4503599627370496)
  | 45 => store (r64 s .x2) 32 .x4
  | 46 => (s.writeReg64 .lr next).setPC (base-3184)
  | 47 =>
    let restored := (s.writeReg64 .sp (address s.sp 96)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 48 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 49 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.FanoutList.ARM64
