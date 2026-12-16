import Models.GSSendSubARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GSSendSub.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 32) 0 ∧ write (s.sp - 32) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => read (r64 s .x1) 48 8
  | 6 => read (r64 s .x2) 16 8
  | 11 => read (r64 s .x1) 64 8
  | 14 => read (r64 s .x1) 72 8
  | 17 => read (r64 s .x1) 56 8
  | 22 => write (r64 s .x1) 16
  | 24 => write (r64 s .x1) 24
  | 26 => s.spAligned = true ∧ read s.sp 24 8
  | 27 => read (r64 s .x1) 8 8
  | 29 => s.spAligned = true ∧ read s.sp 16 8
  | 32 => s.mem.canWrite (r64 s .x2) 1 = true
  | 34 => read (r64 s .x1) 56 8
  | 38 => s.mem.canWrite (r64 s .x2) 1 = true
  | 42 => s.mem.canWrite (r64 s .x2) 1 = true
  | 45 => s.mem.canWrite (r64 s .x2) 1 = true
  | 47 => read (r64 s .x1) 48 8
  | 49 => read (r64 s .x4) 16 8
  | 53 => s.mem.canWrite (r64 s .x2) 1 = true
  | 57 => s.mem.canWrite (r64 s .x2) 1 = true
  | 59 => read (r64 s .x1) 48 8
  | 61 => read (r64 s .x4) 16 8
  | 64 => s.mem.canRead (r64 s .x4) 1 = true
  | 65 => s.mem.canWrite (r64 s .x2) 1 = true
  | 70 => read (r64 s .x1) 64 8
  | 73 => s.mem.canWrite (r64 s .x2) 1 = true
  | 75 => s.mem.canWrite (r64 s .x2) 1 = true
  | 77 => read (r64 s .x1) 72 8
  | 80 => s.mem.canWrite (r64 s .x2) 1 = true
  | 82 => s.mem.canWrite (r64 s .x2) 1 = true
  | 85 => read (r64 s .x1) 40 8
  | 86 => write (r64 s .x1) 8
  | 89 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let flags := fun f => (s.setPState f).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 32
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => load .x2 (r64 s .x1) 48
  | 5 => write .x2 ((r64 s .x0) + (r64 s .x2))
  | 6 => load .x2 (r64 s .x2) 16
  | 7 => write .x3 ((r64 s .x2) + 1)
  | 8 => write .x3 ((r64 s .x3) + 1)
  | 9 => write .x2 ((r64 s .x2) >>> 7)
  | 10 => if !(r64 s .x2 == 0) then s.setPC (base+32) else s.setPC next
  | 11 => load .x2 (r64 s .x1) 64
  | 12 => write .x3 ((r64 s .x3) + (r64 s .x2))
  | 13 => write .x3 ((r64 s .x3) + (r64 s .x2))
  | 14 => load .x2 (r64 s .x1) 72
  | 15 => write .x3 ((r64 s .x3) + (r64 s .x2))
  | 16 => write .x3 ((r64 s .x3) + (r64 s .x2))
  | 17 => load .x2 (r64 s .x1) 56
  | 18 => write .x3 ((r64 s .x3) + 1)
  | 19 => write .x3 ((r64 s .x3) + 1)
  | 20 => write .x2 ((r64 s .x2) >>> 7)
  | 21 => if !(r64 s .x2 == 0) then s.setPC (base+76) else s.setPC next
  | 22 => store (r64 s .x1) 16 .x3
  | 23 => write .x2 1
  | 24 => store (r64 s .x1) 24 .x2
  | 25 => (s.writeReg64 .lr next).setPC (base+51488)
  | 26 => load .x1 s.sp 24
  | 27 => load .x2 (r64 s .x1) 8
  | 28 => if (r64 s .x2 == 0) then s.setPC (base+352) else s.setPC next
  | 29 => load .x3 s.sp 16
  | 30 => write .x2 ((r64 s .x3) + (r64 s .x2))
  | 31 => write .x4 8
  | 32 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 33 => write .x2 ((r64 s .x2) + 1)
  | 34 => load .x4 (r64 s .x1) 56
  | 35 => flags (AddWithCarry64 (r64 s .x4) (~~~128) true).2
  | 36 => if !s.pstate.c then s.setPC (base+168) else s.setPC next
  | 37 => write .x5 ((r64 s .x4) ||| 128)
  | 38 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x5).truncate 8))).setPC next
  | 39 => write .x2 ((r64 s .x2) + 1)
  | 40 => write .x4 ((r64 s .x4) >>> 7)
  | 41 => s.setPC (base+140)
  | 42 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 43 => write .x2 ((r64 s .x2) + 1)
  | 44 => write .x4 18
  | 45 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 46 => write .x2 ((r64 s .x2) + 1)
  | 47 => load .x4 (r64 s .x1) 48
  | 48 => write .x4 ((r64 s .x3) + (r64 s .x4))
  | 49 => load .x4 (r64 s .x4) 16
  | 50 => flags (AddWithCarry64 (r64 s .x4) (~~~128) true).2
  | 51 => if !s.pstate.c then s.setPC (base+228) else s.setPC next
  | 52 => write .x5 ((r64 s .x4) ||| 128)
  | 53 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x5).truncate 8))).setPC next
  | 54 => write .x2 ((r64 s .x2) + 1)
  | 55 => write .x4 ((r64 s .x4) >>> 7)
  | 56 => s.setPC (base+200)
  | 57 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 58 => write .x2 ((r64 s .x2) + 1)
  | 59 => load .x4 (r64 s .x1) 48
  | 60 => write .x4 ((r64 s .x3) + (r64 s .x4))
  | 61 => load .x5 (r64 s .x4) 16
  | 62 => write .x4 ((r64 s .x4) + 32)
  | 63 => if (r64 s .x5 == 0) then s.setPC (base+280) else s.setPC next
  | 64 => write .x6 ((s.mem.read8 (r64 s .x4)).zeroExtend 64)
  | 65 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x6).truncate 8))).setPC next
  | 66 => write .x4 ((r64 s .x4) + 1)
  | 67 => write .x2 ((r64 s .x2) + 1)
  | 68 => write .x5 ((r64 s .x5) - 1)
  | 69 => s.setPC (base+252)
  | 70 => load .x4 (r64 s .x1) 64
  | 71 => if (r64 s .x4 == 0) then s.setPC (base+308) else s.setPC next
  | 72 => write .x5 24
  | 73 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x5).truncate 8))).setPC next
  | 74 => write .x2 ((r64 s .x2) + 1)
  | 75 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 76 => write .x2 ((r64 s .x2) + 1)
  | 77 => load .x4 (r64 s .x1) 72
  | 78 => if (r64 s .x4 == 0) then s.setPC (base+336) else s.setPC next
  | 79 => write .x5 32
  | 80 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x5).truncate 8))).setPC next
  | 81 => write .x2 ((r64 s .x2) + 1)
  | 82 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 83 => write .x2 ((r64 s .x2) + 1)
  | 84 => write .x0 (r64 s .x3)
  | 85 => load .x3 (r64 s .x1) 40
  | 86 => store (r64 s .x1) 8 .x3
  | 87 => (s.writeReg64 .lr next).setPC (base-432)
  | 88 => write .x0 0
  | 89 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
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
      pc, address, word, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try simp [BitVec.add_comm, show (2#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try bv_omega

end Libp2p.GSSendSub.ARM64
