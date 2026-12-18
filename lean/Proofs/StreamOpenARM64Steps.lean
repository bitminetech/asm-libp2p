import Proofs.OnStreamCloseARM64Steps
import Models.StreamOpenARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.StreamOpen.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp-208) 0 ∧ write (s.sp-208) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => s.spAligned = true ∧ write s.sp 32
  | 5 => read (r64 s .x1) 0 8
  | 6 => s.spAligned = true ∧ write s.sp 48
  | 8 => read (r64 s .x3) 8 8
  | 12 => read (r64 s .x3) 1488 8
  | 18 => write (r64 s .x3) 1488
  | 19 => s.spAligned = true ∧ write s.sp 56
  | 21 => s.spAligned = true ∧ write s.sp 64
  | 25 => s.spAligned = true ∧ read s.sp 72 8
  | 27 => s.spAligned = true ∧ read s.sp 16 8
  | 28 => s.spAligned = true ∧ read s.sp 24 8
  | 29 => s.spAligned = true ∧ write s.sp 48
  | 32 => write (r64 s .x3) 24
  | 33 => read (r64 s .x4) 8 8
  | 34 => write (r64 s .x3) 352
  | 35 => read (r64 s .x4) 16 8
  | 36 => write (r64 s .x3) 48
  | 37 => read (r64 s .x4) 24 8
  | 38 => write (r64 s .x3) 288
  | 39 => read (r64 s .x4) 32 8
  | 40 => write (r64 s .x3) 296
  | 42 => s.spAligned = true ∧ write s.sp 56
  | 47 => s.spAligned = true ∧ read s.sp 16 8
  | 51 => s.spAligned = true ∧ read s.sp 48 8
  | 53 => s.spAligned = true ∧ read s.sp 16 8
  | 54 => s.spAligned = true ∧ read s.sp 48 8
  | 56 => s.spAligned = true ∧ read s.sp 24 8
  | 57 => read (r64 s .x4) 0 8
  | 58 => s.spAligned = true ∧ write s.sp 80
  | 60 => s.spAligned = true ∧ write s.sp 56
  | 61 => s.spAligned = true ∧ write s.sp 104
  | 62 => read (r64 s .x3) 288 8
  | 63 => s.spAligned = true ∧ write s.sp 64
  | 65 => s.spAligned = true ∧ write s.sp 88
  | 67 => read (r64 s .x4) 1520 8
  | 68 => s.spAligned = true ∧ write s.sp 72
  | 69 => read (r64 s .x4) 1528 8
  | 70 => s.spAligned = true ∧ write s.sp 160
  | 71 => read (r64 s .x4) 1544 8
  | 72 => s.spAligned = true ∧ write s.sp 168
  | 73 => read (r64 s .x4) 1464 8
  | 74 => s.spAligned = true ∧ write s.sp 176
  | 75 => read (r64 s .x3) 24 8
  | 76 => s.spAligned = true ∧ write s.sp 112
  | 77 => read (r64 s .x3) 96 8
  | 78 => s.spAligned = true ∧ write s.sp 120
  | 79 => read (r64 s .x3) 104 8
  | 80 => s.spAligned = true ∧ write s.sp 128
  | 81 => read (r64 s .x3) 0 8
  | 84 => s.spAligned = true ∧ write s.sp 136
  | 85 => read (r64 s .x3) 112 8
  | 86 => s.spAligned = true ∧ write s.sp 144
  | 88 => s.spAligned = true ∧ write s.sp 152
  | 92 => read (r64 s .x0) 1312 8
  | 97 => s.spAligned = true ∧ write s.sp 96
  | 101 => s.spAligned = true ∧ read s.sp 16 8
  | 102 => s.spAligned = true ∧ read s.sp 24 8
  | 106 => s.spAligned = true ∧ read s.sp 32 8
  | 107 => write (r64 s .x2) 0
  | 109 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 208
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => store s.sp 32 .x2
  | 5 => load .x3 (r64 s .x1) 0
  | 6 => store s.sp 48 .x3
  | 7 => write .x3 (r64 s .x3 + r64 s .x0)
  | 8 => load .x4 (r64 s .x3) 8
  | 9 => write .x5 (0x0)
  | 10 => (s.setPState (logic (r64 s .x4 &&& 1024))).setPC next
  | 11 => if !s.pstate.z then s.setPC (base+76) else s.setPC next
  | 12 => load .x5 (r64 s .x3) 1488
  | 13 => write .x6 (0x1)
  | 14 => (s.setPState (logic (r64 s .x4 &&& 2))).setPC next
  | 15 => if s.pstate.z then s.setPC (base+68) else s.setPC next
  | 16 => write .x6 (0x2)
  | 17 => write .x6 (r64 s .x6 + r64 s .x5)
  | 18 => store (r64 s .x3) 1488 .x6
  | 19 => store s.sp 56 .x5
  | 20 => write .x4 (0x1)
  | 21 => store s.sp 64 .x4
  | 22 => write .x1 (s.sp + 0x30)
  | 23 => write .x2 (s.sp + 0x48)
  | 24 => (s.writeReg64 .lr next).setPC (base-72256)
  | 25 => load .x3 s.sp 72
  | 26 => if r64 s .x3 = 0 then s.setPC (base+404) else s.setPC next
  | 27 => load .x0 s.sp 16
  | 28 => load .x4 s.sp 24
  | 29 => store s.sp 48 .x3
  | 30 => write .x3 (r64 s .x3 + r64 s .x0)
  | 31 => write .x5 (0x3)
  | 32 => store (r64 s .x3) 24 .x5
  | 33 => load .x5 (r64 s .x4) 8
  | 34 => store (r64 s .x3) 352 .x5
  | 35 => load .x5 (r64 s .x4) 16
  | 36 => store (r64 s .x3) 48 .x5
  | 37 => load .x5 (r64 s .x4) 24
  | 38 => store (r64 s .x3) 288 .x5
  | 39 => load .x5 (r64 s .x4) 32
  | 40 => store (r64 s .x3) 296 .x5
  | 41 => write .x5 (0x13)
  | 42 => store s.sp 56 .x5
  | 43 => write .x1 (s.sp + 0x30)
  | 44 => write .x2 (base-80792)
  | 45 => (s.writeReg64 .lr next).setPC (base-70608)
  | 46 => if r64 s .x0 ≠ 0 then s.setPC (base+212) else s.setPC next
  | 47 => load .x0 s.sp 16
  | 48 => write .x1 (s.sp + 0x30)
  | 49 => (s.writeReg64 .lr next).setPC (base-71056)
  | 50 => if r64 s .x0 ≠ 0 then s.setPC (base+212) else s.setPC next
  | 51 => load .x3 s.sp 48
  | 52 => s.setPC (base+424)
  | 53 => load .x0 s.sp 16
  | 54 => load .x3 s.sp 48
  | 55 => write .x3 (r64 s .x3 + r64 s .x0)
  | 56 => load .x4 s.sp 24
  | 57 => load .x4 (r64 s .x4) 0
  | 58 => store s.sp 80 .x4
  | 59 => write .x5 (0x0)
  | 60 => store s.sp 56 .x5
  | 61 => store s.sp 104 .x5
  | 62 => load .x5 (r64 s .x3) 288
  | 63 => store s.sp 64 .x5
  | 64 => write .x5 (r64 s .x4 + 0x5f0)
  | 65 => store s.sp 88 .x5
  | 66 => write .x4 (r64 s .x4 + r64 s .x0)
  | 67 => load .x5 (r64 s .x4) 1520
  | 68 => store s.sp 72 .x5
  | 69 => load .x5 (r64 s .x4) 1528
  | 70 => store s.sp 160 .x5
  | 71 => load .x5 (r64 s .x4) 1544
  | 72 => store s.sp 168 .x5
  | 73 => load .x5 (r64 s .x4) 1464
  | 74 => store s.sp 176 .x5
  | 75 => load .x5 (r64 s .x3) 24
  | 76 => store s.sp 112 .x5
  | 77 => load .x5 (r64 s .x3) 96
  | 78 => store s.sp 120 .x5
  | 79 => load .x5 (r64 s .x3) 104
  | 80 => store s.sp 128 .x5
  | 81 => load .x5 (r64 s .x3) 0
  | 82 => write .x5 (r64 s .x5 <<< 32)
  | 83 => write .x5 (r64 s .x5 >>> 32)
  | 84 => store s.sp 136 .x5
  | 85 => load .x5 (r64 s .x3) 112
  | 86 => store s.sp 144 .x5
  | 87 => write .x6 (-0x1)
  | 88 => store s.sp 152 .x6
  | 89 => write .x7 (0x0)
  | 90 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next
  | 91 => if s.pstate.z then s.setPC (base+388) else s.setPC next
  | 92 => load .x7 (r64 s .x0) 1312
  | 93 => write .x6 (0x170)
  | 94 => write .x5 (r64 s .x5 * r64 s .x6)
  | 95 => write .x7 (r64 s .x7 + r64 s .x5)
  | 96 => write .x7 (r64 s .x7 + 0x78)
  | 97 => store s.sp 96 .x7
  | 98 => write .x1 (s.sp + 0x30)
  | 99 => (s.writeReg64 .lr next).setPC (base-912)
  | 100 => s.setPC (base+420)
  | 101 => load .x0 s.sp 16
  | 102 => load .x1 s.sp 24
  | 103 => write .x1 (r64 s .x1 + 0x18)
  | 104 => (s.writeReg64 .lr next).setPC (base-104592)
  | 105 => write .x3 (0x0)
  | 106 => load .x2 s.sp 32
  | 107 => store (r64 s .x2) 0 .x3
  | 108 => write .x0 (0x0)
  | 109 =>
    let restored := (s.writeReg64 .sp (address s.sp 208)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 110 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (Nat.mul 4 (Fin.val i))) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 111 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [instructions, scalar, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_mk] at *
  all_goals simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at grant
  all_goals simp [address] at pc
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, execLogicalImm, execLogicalShift, evalLogical,logic,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      Slot.low32,Slot.high32,OnStreamClose.ARM64.compare32,VarintLength.ARM64.compareFlags,pc, address, r64, grant, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc,grant]
  all_goals try apply congrArg (s.regs.write _)
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try rw [show BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 4294967295#64 by decide]
  all_goals try bv_omega
  all_goals intro; decide

end Libp2p.StreamOpen.ARM64
