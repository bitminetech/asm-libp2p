import Models.GossipPeerDownARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GossipPeerDown.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 64) 0 ∧ write (s.sp - 64) 8
  | 1 => s.spAligned = true
  | 4 => read (r64 s .x1) 16 8
  | 5 => read (r64 s .x1) 24 8
  | 6 => read (r64 s .x1) 32 8
  | 9 => s.spAligned = true ∧ write s.sp 24
  | 10 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 11 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 13 => s.spAligned = true ∧ read s.sp 40 8
  | 15 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 16 => read (r64 s .x1) 0 8
  | 18 => read (r64 s .x0) 0 8
  | 21 => s.spAligned = true ∧ read s.sp 24 8
  | 22 => s.spAligned = true ∧ read s.sp 32 8
  | 24 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 25 => read (r64 s .x0) 0 8
  | 27 => read (r64 s .x1) 312 8
  | 29 => write (r64 s .x1) 312
  | 32 => read (r64 s .x1) 296 8
  | 34 => write (r64 s .x1) 296
  | 35 => write (r64 s .x0) 0
  | 36 => read (r64 s .x1) 8 8
  | 37 => read (r64 s .x1) 288 8
  | 42 => write (r64 s .x1) 0
  | 45 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 46 => s.spAligned = true ∧ read s.sp 40 8
  | 48 => s.spAligned = true ∧ write s.sp 40
  | 51 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 64
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => write .x3 ((r64 s .x1) + 8)
  | 3 => write .x4 ((r64 s .x0) + 920)
  | 4 => load .x5 (r64 s .x1) 16
  | 5 => load .x6 (r64 s .x1) 24
  | 6 => load .x7 (r64 s .x1) 32
  | 7 => write .x6 ((r64 s .x0) + (r64 s .x6))
  | 8 => write .x7 ((r64 s .x0) + (r64 s .x7))
  | 9 => store s.sp 24 .x3
  | 10 => (s.setMem (pair s.sp 32 .x4 .x5)).setPC next
  | 11 => (s.setMem (pair s.sp 48 .x6 .x7)).setPC next
  | 12 => (s.writeReg64 .lr next).setPC (base-4176)
  | 13 => load .x4 s.sp 40
  | 14 => if (r64 s .x4) = 0 then s.setPC (base+200) else s.setPC next
  | 15 => (s.writeReg64 .x0 (s.mem.read64 (address s.sp 48))).writeReg64 .x1
      (s.mem.read64 (address s.sp 56)) |>.setPC next
  | 16 => load .x4 (r64 s .x1) 0
  | 17 => if (r64 s .x4) = 0 then s.setPC (base+172) else s.setPC next
  | 18 => load .x4 (r64 s .x0) 0
  | 19 => write .x4 ((r64 s .x4) &&& 2)
  | 20 => if (r64 s .x4) = 0 then s.setPC (base+100) else s.setPC next
  | 21 => load .x2 s.sp 24
  | 22 => load .x3 s.sp 32
  | 23 => (s.writeReg64 .lr next).setPC (base+7904)
  | 24 => (s.writeReg64 .x0 (s.mem.read64 (address s.sp 48))).writeReg64 .x1
      (s.mem.read64 (address s.sp 56)) |>.setPC next
  | 25 => load .x4 (r64 s .x0) 0
  | 26 => write .x5 ((r64 s .x4) &&& 1)
  | 27 => load .x6 (r64 s .x1) 312
  | 28 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 29 => store (r64 s .x1) 312 .x6
  | 30 => write .x4 ((r64 s .x4) >>> 2)
  | 31 => write .x5 ((r64 s .x4) &&& 1)
  | 32 => load .x7 (r64 s .x1) 296
  | 33 => write .x7 ((r64 s .x7) - (r64 s .x5))
  | 34 => store (r64 s .x1) 296 .x7
  | 35 => store (r64 s .x0) 0 .xzr
  | 36 => load .x4 (r64 s .x1) 8
  | 37 => load .x5 (r64 s .x1) 288
  | 38 => write .x4 ((r64 s .x4) ||| (r64 s .x6))
  | 39 => write .x4 ((r64 s .x4) ||| (r64 s .x5))
  | 40 => write .x4 ((r64 s .x4) ||| (r64 s .x7))
  | 41 => if (r64 s .x4) ≠ 0 then s.setPC (base+172) else s.setPC next
  | 42 => store (r64 s .x1) 0 .xzr
  | 43 => write .x0 ((r64 s .x0) + 64)
  | 44 => write .x1 ((r64 s .x1) + 456)
  | 45 => (s.setMem (pair s.sp 48 .x0 .x1)).setPC next
  | 46 => load .x4 s.sp 40
  | 47 => write .x4 ((r64 s .x4) - 1)
  | 48 => store s.sp 40 .x4
  | 49 => s.setPC (base+52)
  | 50 => write .x0 0
  | 51 =>
    let restored := (s.writeReg64 .sp (address s.sp 64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 52 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 53 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals first | (intro bad; simp_all) | bv_omega

end Libp2p.GossipPeerDown.ARM64
