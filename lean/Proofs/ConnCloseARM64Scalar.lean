import Models.ConnCloseARM64
import Proofs.ShellSizeARM64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnClose.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 64) 0 ∧ write (s.sp - 64) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => s.spAligned = true ∧ write s.sp 32
  | 5 => s.spAligned = true ∧ write s.sp 56
  | 6 => read (r64 s .x1) 8 8
  | 8 => read (r64 s .x4) 0 8
  | 14 => s.spAligned = true ∧ read s.sp 16 8
  | 15 => s.spAligned = true ∧ read s.sp 56 8
  | 17 => read (r64 s .x1) 0 8
  | 19 => read (r64 s .x4) 0 8
  | 25 => write (r64 s .x4) 0
  | 26 => s.spAligned = true
  | 28 => s.spAligned = true ∧ read s.sp 16 8
  | 29 => s.spAligned = true ∧ read s.sp 56 8
  | 30 => read (r64 s .x1) 8 8
  | 32 => s.spAligned = true ∧ read s.sp 24 8
  | 33 => s.spAligned = true
  | 36 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x2
  | 4 => store s.sp 32 .x3
  | 5 => store s.sp 56 .x1
  | 6 => load .x4 (r64 s .x1) 8
  | 7 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 8 => load .x5 (r64 s .x4) 0
  | 9 => write .x5 ((r64 s .x5) >>> 32)
  | 10 => write .x5 ((r64 s .x5) - 1)
  | 11 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 6)).setPC next
  | 12 => if s.pstate.c then s.setPC (base+140) else s.setPC next
  | 13 => (s.writeReg64 .lr next).setPC (base+81024)
  | 14 => load .x0 s.sp 16
  | 15 => load .x1 s.sp 56
  | 16 => write .x1 ((r64 s .x1) + 8)
  | 17 => load .x4 (r64 s .x1) 0
  | 18 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 19 => load .x5 (r64 s .x4) 0
  | 20 => write .x5 ((r64 s .x5) <<< 32)
  | 21 => write .x5 ((r64 s .x5) >>> 32)
  | 22 => write .x6 7
  | 23 => write .x6 ((r64 s .x6) <<< 32)
  | 24 => write .x5 ((r64 s .x5) + (r64 s .x6))
  | 25 => store (r64 s .x4) 0 .x5
  | 26 => write .x2 (s.sp + 48)
  | 27 => (s.writeReg64 .lr next).setPC (base-720)
  | 28 => load .x0 s.sp 16
  | 29 => load .x1 s.sp 56
  | 30 => load .x4 (r64 s .x1) 8
  | 31 => write .x0 ((r64 s .x0) + (r64 s .x4))
  | 32 => load .x1 s.sp 24
  | 33 => write .x2 (s.sp + 48)
  | 34 => (s.writeReg64 .lr next).setPC (base+160)
  | 35 => write .x0 0
  | 36 =>
    let restored := (s.writeReg64 .sp (address s.sp 64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 37 => s.setPC (r64 s .lr)
  | _ => s

@[simp] theorem scalarAt0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base 4
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    let f := s.sp - 64
    ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next) := rfl

@[simp] theorem scalarAt1 (base : Word) (s : State) : scalar base s 1 = (
    let next := address base 8
    let write := fun r w => (s.writeReg64 r w).setPC next
    write (.gpr 29) s.sp) := rfl

@[simp] theorem scalarAt2 (base : Word) (s : State) : scalar base s 2 = (
    let next := address base 12
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 16 .x0) := rfl

@[simp] theorem scalarAt3 (base : Word) (s : State) : scalar base s 3 = (
    let next := address base 16
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 24 .x2) := rfl

@[simp] theorem scalarAt4 (base : Word) (s : State) : scalar base s 4 = (
    let next := address base 20
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 32 .x3) := rfl

@[simp] theorem scalarAt5 (base : Word) (s : State) : scalar base s 5 = (
    let next := address base 24
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x1) := rfl

@[simp] theorem scalarAt6 (base : Word) (s : State) : scalar base s 6 = (
    let next := address base 28
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base 32
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base 36
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x4) 0) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base 40
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 32)) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base 44
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) - 1)) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base 48
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 6)).setPC next) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base 52
    if s.pstate.c then s.setPC (base+140) else s.setPC next) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base 56
    (s.writeReg64 .lr next).setPC (base+81024)) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base 60
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base 64
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 56) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base 68
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 ((r64 s .x1) + 8)) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base 72
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base 76
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base 80
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x4) 0) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base 84
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 32)) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base 88
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 32)) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base 92
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 7) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base 96
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base 100
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base 104
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 0 .x5) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 48)) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    (s.writeReg64 .lr next).setPC (base-720)) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 56) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 24) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 48)) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    (s.writeReg64 .lr next).setPC (base+160)) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    let restored := (s.writeReg64 .sp (address s.sp 64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_conn_close_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37]
  all_goals try simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at $grant:ident
  all_goals simp [address] at $pc:ident
  all_goals
    simp [execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      VarintLength.ARM64.compareFlags,State.writeReg32,$pc:ident, address, r64, $grant:ident, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try apply congrArg (($s).regs.write _)
  all_goals try simp [BitVec.add_comm, show (2#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try rfl
  all_goals first | (intro bad; simp_all [BitVec.add_comm]) | bv_omega))


end Libp2p.ConnClose.ARM64
