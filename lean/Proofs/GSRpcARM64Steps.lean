import Models.GSRpcARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.GSRpc.ARM64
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
  | 4 => read (r64 s .x1) 16 8
  | 9 => write (r64 s .x1) 32
  | 14 => write (r64 s .x1) 8
  | 16 => s.spAligned = true ∧ read s.sp 24 8
  | 17 => read (r64 s .x1) 0 8
  | 19 => s.spAligned = true ∧ read s.sp 16 8
  | 22 => read (r64 s .x1) 32 8
  | 26 => s.mem.canWrite (r64 s .x2) 1 = true
  | 30 => s.mem.canWrite (r64 s .x2) 1 = true
  | 32 => read (r64 s .x1) 24 8
  | 35 => s.mem.canWrite (r64 s .x2) 1 = true
  | 37 => read (r64 s .x1) 16 8
  | 41 => s.mem.canWrite (r64 s .x2) 1 = true
  | 45 => s.mem.canWrite (r64 s .x2) 1 = true
  | 48 => write (r64 s .x1) 8
  | 50 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 4 => load .x2 (r64 s .x1) 16
  | 5 => write .x3 ((r64 s .x2) + 1)
  | 6 => write .x3 ((r64 s .x3) + 1)
  | 7 => write .x2 ((r64 s .x2) >>> 7)
  | 8 => if !(r64 s .x2 == 0) then s.setPC (base+24) else s.setPC next
  | 9 => store (r64 s .x1) 32 .x3
  | 10 => write .x2 (r64 s .x3)
  | 11 => write .x3 ((r64 s .x3) + 1)
  | 12 => write .x2 ((r64 s .x2) >>> 7)
  | 13 => if !(r64 s .x2 == 0) then s.setPC (base+44) else s.setPC next
  | 14 => store (r64 s .x1) 8 .x3
  | 15 => (s.writeReg64 .lr next).setPC (base-1744)
  | 16 => load .x1 s.sp 24
  | 17 => load .x2 (r64 s .x1) 0
  | 18 => if (r64 s .x2 == 0) then s.setPC (base+192) else s.setPC next
  | 19 => load .x3 s.sp 16
  | 20 => write .x2 ((r64 s .x2) + 24)
  | 21 => write .x2 ((r64 s .x3) + (r64 s .x2))
  | 22 => load .x4 (r64 s .x1) 32
  | 23 => flags (AddWithCarry64 (r64 s .x4) (~~~128) true).2
  | 24 => if !s.pstate.c then s.setPC (base+120) else s.setPC next
  | 25 => write .x5 ((r64 s .x4) ||| 128)
  | 26 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x5).truncate 8))).setPC next
  | 27 => write .x2 ((r64 s .x2) + 1)
  | 28 => write .x4 ((r64 s .x4) >>> 7)
  | 29 => s.setPC (base+92)
  | 30 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 31 => write .x2 ((r64 s .x2) + 1)
  | 32 => load .x4 (r64 s .x1) 24
  | 33 => write .x4 ((r64 s .x4) <<< 3)
  | 34 => write .x4 ((r64 s .x4) + 2)
  | 35 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 36 => write .x2 ((r64 s .x2) + 1)
  | 37 => load .x4 (r64 s .x1) 16
  | 38 => flags (AddWithCarry64 (r64 s .x4) (~~~128) true).2
  | 39 => if !s.pstate.c then s.setPC (base+180) else s.setPC next
  | 40 => write .x5 ((r64 s .x4) ||| 128)
  | 41 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x5).truncate 8))).setPC next
  | 42 => write .x2 ((r64 s .x2) + 1)
  | 43 => write .x4 ((r64 s .x4) >>> 7)
  | 44 => s.setPC (base+152)
  | 45 => (s.setMem (s.mem.write8 (r64 s .x2) ((r64 s .x4).truncate 8))).setPC next
  | 46 => write .x2 ((r64 s .x2) + 1)
  | 47 => write .x2 ((r64 s .x2) - (r64 s .x3))
  | 48 => store (r64 s .x1) 8 .x2
  | 49 => write .x0 0
  | 50 =>
    let restored := (s.writeReg64 .sp (address s.sp 32)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 51 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 52 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.GSRpc.ARM64
