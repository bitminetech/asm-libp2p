import Proofs.OnStreamCloseARM64Steps
import Models.IdxDelARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.IdxDel.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  match i with
  | 0 => read (r64 s .x1) 0 8
  | 1 => read (r64 s .x1) 8 8
  | 2 => read (r64 s .x1) 16 8
  | 6 => read (r64 s .x9) 0 8
  | 15 => read (r64 s .x9) 0 1
  | 33 => s.mem.canRead (r64 s .x0 + (r64 s .x7 <<< (2 : Nat))) 4 = true
  | 57 | 62 => s.mem.canWrite (r64 s .x0 + (r64 s .x6 <<< (2 : Nat))) 4 = true
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun v => (s.setMem (s.mem.write32 (r64 s .x0 + (r64 s .x6 <<< (2 : Nat))) v)).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x3 (r64 s .x1) 0
  | 1 => load .x4 (r64 s .x1) 8
  | 2 => load .x5 (r64 s .x1) 16
  | 3 => write .x6 (r64 s .x3)
  | 4 => write .x8 (r64 s .x4)
  | 5 => write .x9 (r64 s .x8 * r64 s .x5 + r64 s .x2)
  | 6 => load .x10 (r64 s .x9) 0
  | 7 => write .x9 (r64 s .x9 + 8)
  | 8 => write .x11 0x2325
  | 9 => write .x11 ((r64 s .x11 &&& 0xffffffff0000ffff) ||| 0x84220000)
  | 10 => write .x11 ((r64 s .x11 &&& 0xffff0000ffffffff) ||| 0x9ce400000000)
  | 11 => write .x11 ((r64 s .x11 &&& 0x0000ffffffffffff) ||| 0xcbf2000000000000)
  | 12 => write .x12 0x1b3
  | 13 => write .x12 ((r64 s .x12 &&& 0xffff0000ffffffff) ||| 0x10000000000)
  | 14 => if r64 s .x10 = 0 then s.setPC (base+84) else s.setPC next
  | 15 => write .x13 ((s.mem.read8 (r64 s .x9)).setWidth 64)
  | 16 => write .x11 (r64 s .x11 ^^^ r64 s .x13)
  | 17 => write .x11 (r64 s .x11 * r64 s .x12)
  | 18 => write .x9 (r64 s .x9 + 1)
  | 19 => write .x10 (r64 s .x10 - 1)
  | 20 => s.setPC (base+56)
  | 21 => write .x9 0
  | 22 => write .x10 64
  | 23 => write .x12 (r64 s .x11 >>> (63 : Nat))
  | 24 => write .x11 (r64 s .x11 + r64 s .x11)
  | 25 => write .x9 (r64 s .x12 + (r64 s .x9 <<< (1 : Nat)))
  | 26 => ((s.writeReg64 .x12 (r64 s .x9 - r64 s .x3)).setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (r64 s .x3))).setPC next
  | 27 => write .x9 (if s.pstate.c then r64 s .x12 else r64 s .x9)
  | 28 => ((s.writeReg64 .x10 (r64 s .x10 - 1)).setPState (VarintLength.ARM64.compareFlags (r64 s .x10) 1)).setPC next
  | 29 => if !s.pstate.z then s.setPC (base+92) else s.setPC next
  | 30 => cmp (r64 s .x6) (r64 s .x3)
  | 31 => if !s.pstate.z then s.setPC (base+180) else s.setPC next
  | 32 => write .x7 (r64 s .x9)
  | 33 => write .x8 ((s.mem.read32 (r64 s .x0 + (r64 s .x7 <<< (2 : Nat)))).setWidth 64)
  | 34 => if r64 s .x8 = 0 then s.setPC (base+240) else s.setPC next
  | 35 => write .x8 (r64 s .x8 - 1)
  | 36 => cmp (r64 s .x6) (r64 s .x3)
  | 37 => if !s.pstate.z then s.setPC (base+20) else s.setPC next
  | 38 => cmp (r64 s .x8) (r64 s .x4)
  | 39 => if !s.pstate.z then s.setPC (base+164) else s.setPC next
  | 40 => write .x6 (r64 s .x7)
  | 41 => write .x7 (r64 s .x7 + 1)
  | 42 => cmp (r64 s .x7) (r64 s .x3)
  | 43 => write .x7 (if s.pstate.c then 0 else r64 s .x7)
  | 44 => s.setPC (base+132)
  | 45 => cmp (r64 s .x6) (r64 s .x7)
  | 46 => if s.pstate.c && !s.pstate.z then s.setPC (base+208) else s.setPC next
  | 47 => cmp (r64 s .x9) (r64 s .x6)
  | 48 => if !(s.pstate.c && !s.pstate.z) then s.setPC (base+224) else s.setPC next
  | 49 => cmp (r64 s .x9) (r64 s .x7)
  | 50 => if s.pstate.c && !s.pstate.z then s.setPC (base+224) else s.setPC next
  | 51 => s.setPC (base+164)
  | 52 => cmp (r64 s .x9) (r64 s .x6)
  | 53 => if s.pstate.c && !s.pstate.z then s.setPC (base+164) else s.setPC next
  | 54 => cmp (r64 s .x9) (r64 s .x7)
  | 55 => if !(s.pstate.c && !s.pstate.z) then s.setPC (base+164) else s.setPC next
  | 56 => write .x8 (r64 s .x8 + 1)
  | 57 => store ((r64 s .x8).setWidth 32)
  | 58 => write .x6 (r64 s .x7)
  | 59 => s.setPC (base+164)
  | 60 => cmp (r64 s .x6) (r64 s .x3)
  | 61 => if s.pstate.z then s.setPC (base+252) else s.setPC next
  | 62 => store 0
  | 63 => write .x0 0
  | 64 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 65 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield, Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals try bv_omega
  all_goals simp [evalBitfield,decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]

end Libp2p.IdxDel.ARM64
