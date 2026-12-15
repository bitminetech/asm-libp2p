import Proofs.OnStreamCloseARM64Steps
import Models.QuicConfigARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QuicConfig.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 1 => write (r64 s .x1) 0
  | 3 => write (r64 s .x1) 8
  | 4 => read (r64 s .x0) 8 8
  | 5 => write (r64 s .x1) 16
  | 6 => read (r64 s .x0) 16 8
  | 7 => write (r64 s .x1) 24
  | 8 => read (r64 s .x0) 24 8
  | 9 => write (r64 s .x1) 32
  | 10 => read (r64 s .x0) 32 8
  | 11 => write (r64 s .x1) 40
  | 12 => read (r64 s .x0) 40 8
  | 13 => write (r64 s .x1) 48
  | 14 => read (r64 s .x0) 88 8
  | 15 => write (r64 s .x1) 56
  | 16 => read (r64 s .x0) 96 8
  | 17 => write (r64 s .x1) 64
  | 18 => read (r64 s .x0) 712 8
  | 19 => write (r64 s .x1) 72
  | 20 => read (r64 s .x0) 720 8
  | 21 => write (r64 s .x1) 80
  | 22 => read (r64 s .x0) 184 8
  | 23 => write (r64 s .x1) 88
  | 24 => read (r64 s .x0) 728 8
  | 25 => write (r64 s .x1) 96
  | 26 => read (r64 s .x0) 736 8
  | 27 => write (r64 s .x1) 104
  | 28 => read (r64 s .x0) 744 8
  | 29 => write (r64 s .x1) 112
  | 30 => read (r64 s .x0) 752 8
  | 31 => write (r64 s .x1) 120
  | 32 => read (r64 s .x0) 768 8
  | 34 => write (r64 s .x1) 128
  | 35 => read (r64 s .x0) 704 8
  | 38 => write (r64 s .x1) 136
  | 39 => read (r64 s .x0) 760 8
  | 40 => write (r64 s .x1) 144
  | 41 => write (r64 s .x1) 152
  | 42 => write (r64 s .x1) 160
  | 43 => write (r64 s .x1) 168
  | 44 => write (r64 s .x1) 176
  | 45 => write (r64 s .x1) 184
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  match i with
  | 0 => write .x3 192
  | 1 => store (r64 s .x1) 0 .x3
  | 2 => write .x3 1
  | 3 => store (r64 s .x1) 8 .x3
  | 4 => load .x3 (r64 s .x0) 8
  | 5 => store (r64 s .x1) 16 .x3
  | 6 => load .x3 (r64 s .x0) 16
  | 7 => store (r64 s .x1) 24 .x3
  | 8 => load .x3 (r64 s .x0) 24
  | 9 => store (r64 s .x1) 32 .x3
  | 10 => load .x3 (r64 s .x0) 32
  | 11 => store (r64 s .x1) 40 .x3
  | 12 => load .x3 (r64 s .x0) 40
  | 13 => store (r64 s .x1) 48 .x3
  | 14 => load .x3 (r64 s .x0) 88
  | 15 => store (r64 s .x1) 56 .x3
  | 16 => load .x3 (r64 s .x0) 96
  | 17 => store (r64 s .x1) 64 .x3
  | 18 => load .x3 (r64 s .x0) 712
  | 19 => store (r64 s .x1) 72 .x3
  | 20 => load .x3 (r64 s .x0) 720
  | 21 => store (r64 s .x1) 80 .x3
  | 22 => load .x3 (r64 s .x0) 184
  | 23 => store (r64 s .x1) 88 .x3
  | 24 => load .x3 (r64 s .x0) 728
  | 25 => store (r64 s .x1) 96 .x3
  | 26 => load .x3 (r64 s .x0) 736
  | 27 => store (r64 s .x1) 104 .x3
  | 28 => load .x3 (r64 s .x0) 744
  | 29 => store (r64 s .x1) 112 .x3
  | 30 => load .x3 (r64 s .x0) 752
  | 31 => store (r64 s .x1) 120 .x3
  | 32 => load .x3 (r64 s .x0) 768
  | 33 => write .x3 (r64 s .x3 + 16384)
  | 34 => store (r64 s .x1) 128 .x3
  | 35 => load .x3 (r64 s .x0) 704
  | 36 => write .x3 (evalBitfield .W64 .UBFM (r64 s .x3) (r64 s .x3) 1 63)
  | 37 => write .x3 (r64 s .x3 &&& 1)
  | 38 => store (r64 s .x1) 136 .x3
  | 39 => load .x3 (r64 s .x0) 760
  | 40 => store (r64 s .x1) 144 .x3
  | 41 => store (r64 s .x1) 152 .xzr
  | 42 => store (r64 s .x1) 160 .xzr
  | 43 => store (r64 s .x1) 168 .xzr
  | 44 => store (r64 s .x1) 176 .xzr
  | 45 => store (r64 s .x1) 184 .xzr
  | 46 => write .x0 0
  | 47 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 48 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execBitfield, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  rw [BitVec.add_comm (16384#64)]

end Libp2p.QuicConfig.ARM64
