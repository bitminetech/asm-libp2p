import Models.CtlPruneARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.CtlPrune.ARM64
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
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => s.spAligned = true ∧ write s.sp 32
  | 5 => read (r64 s .x1) 0 8
  | 7 => s.spAligned = true ∧ write s.sp 40
  | 8 => read (r64 s .x1) 8 8
  | 9 => s.spAligned = true ∧ write s.sp 48
  | 10 => s.spAligned = true ∧ write s.sp 56
  | 12 => s.spAligned = true ∧ write s.sp 64
  | 13 => read (r64 s .x1) 24 8
  | 14 => s.spAligned = true ∧ write s.sp 72
  | 15 => s.spAligned = true ∧ read s.sp 40 8
  | 16 => s.spAligned = true ∧ read s.sp 48 8
  | 19 => s.spAligned = true ∧ write s.sp 80
  | 20 => s.spAligned = true ∧ write s.sp 88
  | 21 => s.spAligned = true
  | 23 => s.spAligned = true ∧ read s.sp 80 8
  | 26 => s.spAligned = true ∧ read s.sp 40 8
  | 27 => s.spAligned = true ∧ read s.sp 48 8
  | 28 => s.spAligned = true ∧ read s.sp 120 8
  | 30 => s.spAligned = true ∧ write s.sp 40
  | 32 => s.spAligned = true ∧ write s.sp 48
  | 33 => s.spAligned = true ∧ read s.sp 88 8
  | 34 => s.spAligned = true ∧ read s.sp 96 8
  | 35 => s.spAligned = true ∧ read s.sp 104 8
  | 41 => s.spAligned = true ∧ write s.sp 56
  | 42 => s.spAligned = true ∧ read s.sp 112 8
  | 43 => s.spAligned = true ∧ write s.sp 64
  | 55 => s.spAligned = true ∧ write s.sp 72
  | 57 => s.spAligned = true ∧ read s.sp 64 8
  | 60 => s.spAligned = true ∧ read s.sp 56 8
  | 61 => s.spAligned = true ∧ read s.sp 16 8
  | 62 => read (r64 s .x6) 16 8
  | 63 => s.spAligned = true ∧ read s.sp 24 8
  | 64 => s.spAligned = true ∧ read s.sp 32 8
  | 66 => read (r64 s .x1) 0 8
  | 68 => read (r64 s .x1) 16 8
  | 75 => s.mem.canRead ((r64 s .x5) + (r64 s .x3)) 1 = true
  | 76 => s.mem.canRead ((r64 s .x2) + (r64 s .x3)) 1 = true
  | 85 => s.spAligned = true ∧ write s.sp 32
  | 86 => read (r64 s .x0) 0 8
  | 89 => s.spAligned = true ∧ read s.sp 16 8
  | 93 => s.spAligned = true ∧ read s.sp 32 8
  | 94 => s.spAligned = true ∧ read s.sp 16 8
  | 95 => read (r64 s .x1) 32 8
  | 96 => s.spAligned = true ∧ read s.sp 72 8
  | 98 => read (r64 s .x0) 16 8
  | 101 => write (r64 s .x0) 16
  | 103 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 3 => store s.sp 24 .x2
  | 4 => store s.sp 32 .x3
  | 5 => load .x4 (r64 s .x1) 0
  | 6 => write .x4 ((r64 s .x0) + (r64 s .x4))
  | 7 => store s.sp 40 .x4
  | 8 => load .x5 (r64 s .x1) 8
  | 9 => store s.sp 48 .x5
  | 10 => store s.sp 56 .xzr
  | 11 => write .x6 18446744073709551615
  | 12 => store s.sp 64 .x6
  | 13 => load .x6 (r64 s .x1) 24
  | 14 => store s.sp 72 .x6
  | 15 => load .x4 s.sp 40
  | 16 => load .x5 s.sp 48
  | 17 => write .x0 ((r64 s .x4) &&& 18446744073709551608)
  | 18 => write .x6 ((r64 s .x4) &&& 7)
  | 19 => store s.sp 80 .x6
  | 20 => store s.sp 88 .x5
  | 21 => write .x1 (s.sp + 80)
  | 22 => (s.writeReg64 .lr next).setPC (base-47936)
  | 23 => load .x4 s.sp 80
  | 24 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next
  | 25 => if !s.pstate.z then s.setPC (base+228) else s.setPC next
  | 26 => load .x4 s.sp 40
  | 27 => load .x5 s.sp 48
  | 28 => load .x6 s.sp 120
  | 29 => write .x7 ((r64 s .x4) + (r64 s .x6))
  | 30 => store s.sp 40 .x7
  | 31 => write .x5 ((r64 s .x5) - (r64 s .x6))
  | 32 => store s.sp 48 .x5
  | 33 => load .x5 s.sp 88
  | 34 => load .x6 s.sp 96
  | 35 => load .x7 s.sp 104
  | 36 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 37 => if !s.pstate.z then s.setPC (base+180) else s.setPC next
  | 38 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 39 => if !s.pstate.z then s.setPC (base+60) else s.setPC next
  | 40 => write .x7 ((r64 s .x4) + (r64 s .x7))
  | 41 => store s.sp 56 .x7
  | 42 => load .x7 s.sp 112
  | 43 => store s.sp 64 .x7
  | 44 => s.setPC (base+60)
  | 45 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next
  | 46 => if !s.pstate.z then s.setPC (base+60) else s.setPC next
  | 47 => if (r64 s .x6) ≠ 0 then s.setPC (base+60) else s.setPC next
  | 48 => write .x8 1350
  | 49 => write .x8 ((r64 s .x8) <<< 6)
  | 50 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x8))).setPC next
  | 51 => if !s.pstate.c then s.setPC (base+212) else s.setPC next
  | 52 => write .x7 (r64 s .x8)
  | 53 => write .x8 1000
  | 54 => write .x7 ((r64 s .x7) * (r64 s .x8))
  | 55 => store s.sp 72 .x7
  | 56 => s.setPC (base+60)
  | 57 => load .x4 s.sp 64
  | 58 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 257)).setPC next
  | 59 => if s.pstate.c then s.setPC (base+408) else s.setPC next
  | 60 => load .x5 s.sp 56
  | 61 => load .x6 s.sp 16
  | 62 => load .x6 (r64 s .x6) 16
  | 63 => load .x1 s.sp 24
  | 64 => load .x0 s.sp 32
  | 65 => if (r64 s .x6) = 0 then s.setPC (base+408) else s.setPC next
  | 66 => load .x7 (r64 s .x1) 0
  | 67 => if (r64 s .x7) = 0 then s.setPC (base+324) else s.setPC next
  | 68 => load .x7 (r64 s .x1) 16
  | 69 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x4))).setPC next
  | 70 => if !s.pstate.z then s.setPC (base+324) else s.setPC next
  | 71 => write .x2 ((r64 s .x1) + 32)
  | 72 => write .x3 0
  | 73 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) (r64 s .x4))).setPC next
  | 74 => if s.pstate.z then s.setPC (base+340) else s.setPC next
  | 75 => write .x7 ((s.mem.read8 ((r64 s .x5) + (r64 s .x3))).setWidth 64)
  | 76 => write .x8 ((s.mem.read8 ((r64 s .x2) + (r64 s .x3))).setWidth 64)
  | 77 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x8))).setPC next
  | 78 => if !s.pstate.z then s.setPC (base+324) else s.setPC next
  | 79 => write .x3 ((r64 s .x3) + 1)
  | 80 => s.setPC (base+292)
  | 81 => write .x0 ((r64 s .x0) + 64)
  | 82 => write .x1 ((r64 s .x1) + 456)
  | 83 => write .x6 ((r64 s .x6) - 1)
  | 84 => s.setPC (base+260)
  | 85 => store s.sp 32 .x0
  | 86 => load .x4 (r64 s .x0) 0
  | 87 => write .x4 ((r64 s .x4) &&& 2)
  | 88 => if (r64 s .x4) = 0 then s.setPC (base+372) else s.setPC next
  | 89 => load .x2 s.sp 16
  | 90 => write .x2 ((r64 s .x2) + 32)
  | 91 => write .x3 ((r64 s .x2) + 8)
  | 92 => (s.writeReg64 .lr next).setPC (base-67024)
  | 93 => load .x0 s.sp 32
  | 94 => load .x1 s.sp 16
  | 95 => load .x1 (r64 s .x1) 32
  | 96 => load .x2 s.sp 72
  | 97 => write .x1 ((r64 s .x1) + (r64 s .x2))
  | 98 => load .x2 (r64 s .x0) 16
  | 99 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x2) (r64 s .x1))).setPC next
  | 100 => if s.pstate.c then s.setPC (base+408) else s.setPC next
  | 101 => store (r64 s .x0) 16 .x1
  | 102 => write .x0 0
  | 103 =>
    let restored := (s.writeReg64 .sp (address s.sp 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 104 => s.setPC (r64 s .lr)
  | _ => s

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 105 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end Libp2p.CtlPrune.ARM64
