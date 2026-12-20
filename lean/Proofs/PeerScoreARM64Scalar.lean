import Models.PeerScoreARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.PeerScore.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 160) 0 ∧ write (s.sp - 160) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 5 => s.spAligned = true ∧ write s.sp 64 ∧ write s.sp 72
  | 6 => s.spAligned = true ∧ write s.sp 80 ∧ write s.sp 88
  | 9 => read (r64 s .x2) 0 8
  | 13 => read (r64 s .x27) 920 8
  | 16 => s.spAligned = true ∧ write s.sp 112
  | 18 => s.spAligned = true
  | 19 => s.spAligned = true
  | 21 => s.spAligned = true ∧ read s.sp 120 8
  | 24 => read (r64 s .x27) 1352 8
  | 28 => s.spAligned = true ∧ write s.sp 128
  | 30 => s.spAligned = true
  | 31 => s.spAligned = true
  | 33 => s.spAligned = true ∧ read s.sp 136 8
  | 39 => s.spAligned = true ∧ write s.sp 128
  | 40 => s.spAligned = true ∧ write s.sp 136
  | 41 => s.spAligned = true ∧ write s.sp 152
  | 43 => s.spAligned = true
  | 44 => s.spAligned = true
  | 46 => s.spAligned = true ∧ read s.sp 144 8
  | 47 => s.spAligned = true ∧ read s.sp 136 8
  | 48 => s.spAligned = true ∧ read s.sp 152 8
  | 52 => read (r64 s .x25) 0 8
  | 55 => read (r64 s .x25) 8 8
  | 57 => read (r64 s .x24) 16 8
  | 62 => read (r64 s .x24) 24 8
  | 64 => read (r64 s .x24) 8 8
  | 67 => read (r64 s .x24) 88 8
  | 70 => read (r64 s .x25) 32 8
  | 71 => read (r64 s .x24) 72 8
  | 76 => read (r64 s .x24) 56 8
  | 79 => read (r64 s .x25) 24 8
  | 80 => read (r64 s .x24) 32 8
  | 83 => read (r64 s .x25) 40 8
  | 84 => read (r64 s .x24) 104 8
  | 87 => read (r64 s .x25) 48 8
  | 89 => read (r64 s .x24) 120 8
  | 92 => read (r64 s .x24) 0 8
  | 97 => read (r64 s .x27) 1040 8
  | 101 => read (r64 s .x19) 120 8
  | 102 => read (r64 s .x27) 992 8
  | 105 => s.spAligned = true ∧ write s.sp 96
  | 108 => s.spAligned = true
  | 110 => s.spAligned = true ∧ read s.sp 104 8
  | 111 => s.spAligned = true ∧ read s.sp 96 8
  | 112 => read (r64 s .x27) 1008 8
  | 118 => read (r64 s .x27) 1000 8
  | 121 => read (r64 s .x19) 128 8
  | 122 => read (r64 s .x27) 1024 8
  | 127 => read (r64 s .x27) 1016 8
  | 130 => write (r64 s .x26) 0
  | 132 => s.spAligned = true ∧ read s.sp 80 8 ∧ read s.sp 88 8
  | 133 => s.spAligned = true ∧ read s.sp 64 8 ∧ read s.sp 72 8
  | 134 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 135 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 136 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 137 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 160
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => (s.setMem (pair s.sp 16 .x19 .x20)).setPC next
  | 3 => (s.setMem (pair s.sp 32 .x21 .x22)).setPC next
  | 4 => (s.setMem (pair s.sp 48 .x23 .x24)).setPC next
  | 5 => (s.setMem (pair s.sp 64 .x25 .x26)).setPC next
  | 6 => (s.setMem (pair s.sp 80 .x27 .x28)).setPC next
  | 7 => write .x27 (r64 s .x0)
  | 8 => write .x19 (r64 s .x1)
  | 9 => load .x23 (r64 s .x2) 0
  | 10 => write .x26 (r64 s .x3)
  | 11 => write .x0 (r64 s .x1)
  | 12 => (s.writeVReg64 16 0).setPC next
  | 13 => load .x9 (r64 s .x27) 920
  | 14 => if (r64 s .x9) = 0 then s.setPC (base+520) else s.setPC next
  | 15 => write .x0 ((r64 s .x0) - (r64 s .x27))
  | 16 => store s.sp 112 .x0
  | 17 => write .x0 (r64 s .x27)
  | 18 => write .x1 (s.sp + 112)
  | 19 => write .x2 (s.sp + 120)
  | 20 => (s.writeReg64 .lr next).setPC (base-27584)
  | 21 => load .x0 s.sp 120
  | 22 => write .x20 (r64 s .x0)
  | 23 => write .x21 0
  | 24 => load .x22 (r64 s .x27) 1352
  | 25 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x21) (r64 s .x22))).setPC next
  | 26 => if s.pstate.c then s.setPC (base+388) else s.setPC next
  | 27 => write .x0 (r64 s .x21)
  | 28 => store s.sp 128 .x0
  | 29 => write .x0 (r64 s .x27)
  | 30 => write .x1 (s.sp + 128)
  | 31 => write .x2 (s.sp + 136)
  | 32 => (s.writeReg64 .lr next).setPC (base-80)
  | 33 => load .x0 s.sp 136
  | 34 => if (r64 s .x0) = 0 then s.setPC (base+380) else s.setPC next
  | 35 => write .x0 ((r64 s .x27) + (r64 s .x0))
  | 36 => write .x24 (r64 s .x0)
  | 37 => write .x0 (r64 s .x20)
  | 38 => write .x1 (r64 s .x21)
  | 39 => store s.sp 128 .x0
  | 40 => store s.sp 136 .x1
  | 41 => store s.sp 152 .x4
  | 42 => write .x0 (r64 s .x27)
  | 43 => write .x1 (s.sp + 128)
  | 44 => write .x2 (s.sp + 144)
  | 45 => (s.writeReg64 .lr next).setPC (base-27456)
  | 46 => load .x0 s.sp 144
  | 47 => load .x1 s.sp 136
  | 48 => load .x4 s.sp 152
  | 49 => write .x0 ((r64 s .x27) + (r64 s .x0))
  | 50 => write .x25 (r64 s .x0)
  | 51 => (s.writeVReg64 17 0).setPC next
  | 52 => load .x9 (r64 s .x25) 0
  | 53 => (s.setPState (logic (r64 s .x9 &&& 2))).setPC next
  | 54 => if s.pstate.z then s.setPC (base+316) else s.setPC next
  | 55 => load .x10 (r64 s .x25) 8
  | 56 => write .x10 ((r64 s .x23) - (r64 s .x10))
  | 57 => load .x11 (r64 s .x24) 16
  | 58 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) 0)).setPC next
  | 59 => write .x11 (if s.pstate.z then 1 else r64 s .x11)
  | 60 => write .x12 (if r64 s .x11 = 0 then 0 else r64 s .x10 / r64 s .x11)
  | 61 =>
    let v := fixedToFp fpFormat64 true .RNE 0 (r64 s .x12)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 62 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 24))).setPC next
  | 63 =>
    let v := fpMinMax fpFormat64 false false (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 64 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 8))).setPC next
  | 65 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 66 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next
  | 67 => load .x11 (r64 s .x24) 88
  | 68 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x10) (r64 s .x11))).setPC next
  | 69 => if (ConditionHolds .LS s.pstate) then s.setPC (base+316) else s.setPC next
  | 70 => (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 32))).setPC next
  | 71 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 72))).setPC next
  | 72 =>
    let v := fpCmp fpFormat64 false (s.readVReg64 0) (s.readVReg64 1)
    ((s.setPState v.1).orFpsr v.2).setPC next
  | 73 => if (!s.pstate.n) then s.setPC (base+316) else s.setPC next
  | 74 =>
    let v := fpSub fpFormat64 .RNE (s.readVReg64 1) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 75 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 76 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 56))).setPC next
  | 77 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 78 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next
  | 79 => (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 24))).setPC next
  | 80 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 32))).setPC next
  | 81 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 82 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next
  | 83 => (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 40))).setPC next
  | 84 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 104))).setPC next
  | 85 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 86 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next
  | 87 => (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 48))).setPC next
  | 88 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 89 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 120))).setPC next
  | 90 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 91 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next
  | 92 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 0))).setPC next
  | 93 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 94 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next
  | 95 => write .x21 ((r64 s .x21) + 1)
  | 96 => s.setPC (base+100)
  | 97 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1040))).setPC next
  | 98 =>
    let v := fpCmp fpFormat64 false (s.readVReg64 1) 0
    ((s.setPState v.1).orFpsr v.2).setPC next
  | 99 => if (ConditionHolds .LE s.pstate) then s.setPC (base+404) else s.setPC next
  | 100 =>
    let v := fpMinMax fpFormat64 false false (s.readVReg64 16) (s.readVReg64 1)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next
  | 101 => (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x19) 120))).setPC next
  | 102 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 992))).setPC next
  | 103 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 104 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next
  | 105 => (s.setMem (s.mem.write64 (address s.sp 96) (s.readVReg64 16))).setPC next
  | 106 => write .x0 (r64 s .x27)
  | 107 => write .x1 ((r64 s .x19) + 96)
  | 108 => write .x2 (s.sp + 104)
  | 109 => (s.writeReg64 .lr next).setPC (base+560)
  | 110 => load .x0 s.sp 104
  | 111 => (s.writeVReg64 16 (s.mem.read64 (address s.sp 96))).setPC next
  | 112 => load .x9 (r64 s .x27) 1008
  | 113 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) (r64 s .x9))).setPC next
  | 114 => if (ConditionHolds .LS s.pstate) then s.setPC (base+484) else s.setPC next
  | 115 => write .x0 ((r64 s .x0) - (r64 s .x9))
  | 116 =>
    let v := fixedToFp fpFormat64 true .RNE 0 (r64 s .x0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 117 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 118 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1000))).setPC next
  | 119 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 120 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next
  | 121 => (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x19) 128))).setPC next
  | 122 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1024))).setPC next
  | 123 =>
    let v := fpCmp fpFormat64 false (s.readVReg64 0) (s.readVReg64 1)
    ((s.setPState v.1).orFpsr v.2).setPC next
  | 124 => if (ConditionHolds .LE s.pstate) then s.setPC (base+520) else s.setPC next
  | 125 =>
    let v := fpSub fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 126 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next
  | 127 => (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1016))).setPC next
  | 128 =>
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next
  | 129 =>
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next
  | 130 => (s.setMem (s.mem.write64 (address (r64 s .x26) 0) (s.readVReg64 16))).setPC next
  | 131 => write .x0 0
  | 132 => ((s.writeReg64 .x27 (s.mem.read64 (address s.sp 80))).writeReg64 .x28 (s.mem.read64 (address s.sp 88))).setPC next
  | 133 => ((s.writeReg64 .x25 (s.mem.read64 (address s.sp 64))).writeReg64 .x26 (s.mem.read64 (address s.sp 72))).setPC next
  | 134 => ((s.writeReg64 .x23 (s.mem.read64 (address s.sp 48))).writeReg64 .x24 (s.mem.read64 (address s.sp 56))).setPC next
  | 135 => ((s.writeReg64 .x21 (s.mem.read64 (address s.sp 32))).writeReg64 .x22 (s.mem.read64 (address s.sp 40))).setPC next
  | 136 => ((s.writeReg64 .x19 (s.mem.read64 (address s.sp 16))).writeReg64 .x20 (s.mem.read64 (address s.sp 24))).setPC next
  | 137 =>
    let restored := (s.writeReg64 .sp (address s.sp 160)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 138 => s.setPC (r64 s .lr)
  | _ => s

@[simp] theorem scalarAt0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base 4
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    let f := s.sp - 160
    ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next) := rfl

@[simp] theorem scalarAt1 (base : Word) (s : State) : scalar base s 1 = (
    let next := address base 8
    let write := fun r w => (s.writeReg64 r w).setPC next
    write (.gpr 29) s.sp) := rfl

@[simp] theorem scalarAt2 (base : Word) (s : State) : scalar base s 2 = (
    let next := address base 12
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    (s.setMem (pair s.sp 16 .x19 .x20)).setPC next) := rfl

@[simp] theorem scalarAt3 (base : Word) (s : State) : scalar base s 3 = (
    let next := address base 16
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    (s.setMem (pair s.sp 32 .x21 .x22)).setPC next) := rfl

@[simp] theorem scalarAt4 (base : Word) (s : State) : scalar base s 4 = (
    let next := address base 20
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    (s.setMem (pair s.sp 48 .x23 .x24)).setPC next) := rfl

@[simp] theorem scalarAt5 (base : Word) (s : State) : scalar base s 5 = (
    let next := address base 24
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    (s.setMem (pair s.sp 64 .x25 .x26)).setPC next) := rfl

@[simp] theorem scalarAt6 (base : Word) (s : State) : scalar base s 6 = (
    let next := address base 28
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    (s.setMem (pair s.sp 80 .x27 .x28)).setPC next) := rfl

@[simp] theorem scalarAt7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base 32
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x27 (r64 s .x0)) := rfl

@[simp] theorem scalarAt8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base 36
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x19 (r64 s .x1)) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base 40
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x23 (r64 s .x2) 0) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base 44
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x26 (r64 s .x3)) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base 48
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x1)) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base 52
    (s.writeVReg64 16 0).setPC next) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base 56
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x27) 920) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base 60
    if (r64 s .x9) = 0 then s.setPC (base+520) else s.setPC next) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base 64
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) - (r64 s .x27))) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base 68
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x0) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base 72
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x27)) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base 76
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 112)) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base 80
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 120)) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base 84
    (s.writeReg64 .lr next).setPC (base-27584)) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base 88
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 120) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base 92
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x20 (r64 s .x0)) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base 96
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x21 0) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base 100
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x22 (r64 s .x27) 1352) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base 104
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x21) (r64 s .x22))).setPC next) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    if s.pstate.c then s.setPC (base+388) else s.setPC next) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x21)) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x0) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x27)) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 128)) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 136)) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    (s.writeReg64 .lr next).setPC (base-80)) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 136) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    if (r64 s .x0) = 0 then s.setPC (base+380) else s.setPC next) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x27) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x24 (r64 s .x0)) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base 152
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x20)) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base 156
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (r64 s .x21)) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base 160
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x0) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base 164
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 136 .x1) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base 168
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 152 .x4) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base 172
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x27)) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base 176
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 128)) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base 180
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 144)) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base 184
    (s.writeReg64 .lr next).setPC (base-27456)) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base 188
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 144) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base 192
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 136) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base 196
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 152) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base 200
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x27) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base 204
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x25 (r64 s .x0)) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base 208
    (s.writeVReg64 17 0).setPC next) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base 212
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x25) 0) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base 216
    (s.setPState (logic (r64 s .x9 &&& 2))).setPC next) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base 220
    if s.pstate.z then s.setPC (base+316) else s.setPC next) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base 224
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x10 (r64 s .x25) 8) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base 228
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x10 ((r64 s .x23) - (r64 s .x10))) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base 232
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x11 (r64 s .x24) 16) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base 236
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) 0)).setPC next) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base 240
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x11 (if s.pstate.z then 1 else r64 s .x11)) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base 244
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x12 (if r64 s .x11 = 0 then 0 else r64 s .x10 / r64 s .x11)) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base 248
    let v := fixedToFp fpFormat64 true .RNE 0 (r64 s .x12)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base 252
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 24))).setPC next) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base 256
    let v := fpMinMax fpFormat64 false false (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base 260
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 8))).setPC next) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base 264
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base 268
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base 272
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x11 (r64 s .x24) 88) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base 276
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x10) (r64 s .x11))).setPC next) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base 280
    if (ConditionHolds .LS s.pstate) then s.setPC (base+316) else s.setPC next) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base 284
    (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 32))).setPC next) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base 288
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 72))).setPC next) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base 292
    let v := fpCmp fpFormat64 false (s.readVReg64 0) (s.readVReg64 1)
    ((s.setPState v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base 296
    if (!s.pstate.n) then s.setPC (base+316) else s.setPC next) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base 300
    let v := fpSub fpFormat64 .RNE (s.readVReg64 1) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base 304
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base 308
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 56))).setPC next) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base 312
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base 316
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base 320
    (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 24))).setPC next) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base 324
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 32))).setPC next) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base 328
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base 332
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base 336
    (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 40))).setPC next) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base 340
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 104))).setPC next) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base 344
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base 348
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base 352
    (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x25) 48))).setPC next) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base 356
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base 360
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 120))).setPC next) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base 364
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base 368
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 7)
    ((s.writeVReg64 17 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base 372
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x24) 0))).setPC next) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base 376
    let v := fpMul fpFormat64 .RNE (s.readVReg64 17) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base 380
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base 384
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x21 ((r64 s .x21) + 1)) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    s.setPC (base+100)) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base 392
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1040))).setPC next) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base 396
    let v := fpCmp fpFormat64 false (s.readVReg64 1) 0
    ((s.setPState v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base 400
    if (ConditionHolds .LE s.pstate) then s.setPC (base+404) else s.setPC next) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base 404
    let v := fpMinMax fpFormat64 false false (s.readVReg64 16) (s.readVReg64 1)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base 408
    (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x19) 120))).setPC next) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base 412
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 992))).setPC next) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base 416
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base 420
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base 424
    (s.setMem (s.mem.write64 (address s.sp 96) (s.readVReg64 16))).setPC next) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base 428
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x27)) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base 432
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 ((r64 s .x19) + 96)) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base 436
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 104)) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base 440
    (s.writeReg64 .lr next).setPC (base+560)) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base 444
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 104) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base 448
    (s.writeVReg64 16 (s.mem.read64 (address s.sp 96))).setPC next) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base 452
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x27) 1008) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base 456
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) (r64 s .x9))).setPC next) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base 460
    if (ConditionHolds .LS s.pstate) then s.setPC (base+484) else s.setPC next) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base 464
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) - (r64 s .x9))) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base 468
    let v := fixedToFp fpFormat64 true .RNE 0 (r64 s .x0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base 472
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base 476
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1000))).setPC next) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base 480
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base 484
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base 488
    (s.writeVReg64 0 (s.mem.read64 (address (r64 s .x19) 128))).setPC next) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base 492
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1024))).setPC next) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base 496
    let v := fpCmp fpFormat64 false (s.readVReg64 0) (s.readVReg64 1)
    ((s.setPState v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base 500
    if (ConditionHolds .LE s.pstate) then s.setPC (base+520) else s.setPC next) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base 504
    let v := fpSub fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base 508
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 0)
    ((s.writeVReg64 0 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base 512
    (s.writeVReg64 1 (s.mem.read64 (address (r64 s .x27) 1016))).setPC next) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base 516
    let v := fpMul fpFormat64 .RNE (s.readVReg64 0) (s.readVReg64 1)
    ((s.writeVReg64 7 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base 520
    let v := fpAdd fpFormat64 .RNE (s.readVReg64 16) (s.readVReg64 7)
    ((s.writeVReg64 16 v.1).orFpsr v.2).setPC next) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base 524
    (s.setMem (s.mem.write64 (address (r64 s .x26) 0) (s.readVReg64 16))).setPC next) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base 528
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base 532
    ((s.writeReg64 .x27 (s.mem.read64 (address s.sp 80))).writeReg64 .x28 (s.mem.read64 (address s.sp 88))).setPC next) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base 536
    ((s.writeReg64 .x25 (s.mem.read64 (address s.sp 64))).writeReg64 .x26 (s.mem.read64 (address s.sp 72))).setPC next) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base 540
    ((s.writeReg64 .x23 (s.mem.read64 (address s.sp 48))).writeReg64 .x24 (s.mem.read64 (address s.sp 56))).setPC next) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base 544
    ((s.writeReg64 .x21 (s.mem.read64 (address s.sp 32))).writeReg64 .x22 (s.mem.read64 (address s.sp 40))).setPC next) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base 548
    ((s.writeReg64 .x19 (s.mem.read64 (address s.sp 16))).writeReg64 .x20 (s.mem.read64 (address s.sp 24))).setPC next) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base 552
    let restored := (s.writeReg64 .sp (address s.sp 160)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_score_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138]
  all_goals try simp [allowed, address, r64, State.readReg64, BitVec.sub_eq_add_neg] at $grant:ident
  all_goals simp [address] at $pc:ident
  all_goals
    simp [execDataProc2,SimdMemSize.bytes,execBitfield,Program.evalInst, execInstWithSvc, execStp, execLdp, execLdr, execStr, execMoveWide, execDataProc3, execCondSelect, ConditionHolds, logic, execLogicalImm, execLogicalShift, evalLogical,
      execAddSubImm, execAddSubShift, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, extendVal, Memory.readSized, Memory.writeSized, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, State.setPState, State.setMem, State.readReg,
      VarintLength.ARM64.compareFlags,State.writeReg32,$pc:ident, address, r64, $grant:ident, AddWithCarry64, AddWithCarry32,
      evalAddSub, shiftVal, shift64, shift32, BitVec.sub_eq_add_neg, State.readReg64, State.readReg32]
  all_goals try simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le, BitVec.add_assoc]
  all_goals try simp only [State.writeVReg64,State.writeVReg128,State.orFpsr,$pc:ident,word,BitVec.add_assoc]
  all_goals try exact ⟨rfl,rfl⟩
  all_goals try apply congrArg (($s).regs.write _)
  all_goals try simp [BitVec.add_comm, show (2#64).msb = false by decide]
  all_goals try split <;> rfl
  all_goals try simp [evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl, show (BitfieldOp.UBFM == .SBFM) = false from rfl]
  all_goals try rfl
  all_goals try exact ⟨rfl,rfl⟩
  all_goals try (cases ($s).pstate.z <;> rfl)
  all_goals try (intro bad; simp_all [BitVec.add_comm])
  all_goals try bv_omega))


end Libp2p.PeerScore.ARM64
