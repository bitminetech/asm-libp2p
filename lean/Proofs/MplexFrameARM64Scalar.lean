import Models.MplexFrameARM64
import Proofs.ShellSizeARM64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 256) 0 ∧ write (s.sp - 256) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => s.spAligned = true ∧ write s.sp 32
  | 5 => s.spAligned = true ∧ write s.sp 56
  | 6 => read (r64 s .x1) 0 8
  | 7 => s.spAligned = true ∧ write s.sp 48
  | 8 => read (r64 s .x1) 16 8
  | 14 => read (r64 s .x1) 8 8
  | 18 => read (r64 s .x1) 8 8
  | 23 => write (r64 s .x4) 1472
  | 25 => write (r64 s .x4) 1464
  | 27 => write (r64 s .x4) 1480
  | 28 => read (r64 s .x4) 1520 8
  | 29 => s.spAligned = true ∧ write s.sp 64
  | 30 => read (r64 s .x1) 8 8
  | 32 => s.spAligned = true ∧ write s.sp 72
  | 34 => s.spAligned = true ∧ write s.sp 80
  | 35 => s.spAligned = true
  | 36 => s.spAligned = true
  | 38 => s.spAligned = true ∧ read s.sp 56 8
  | 39 => read (r64 s .x1) 8 8
  | 41 => s.spAligned = true ∧ read s.sp 88 8
  | 46 => s.spAligned = true ∧ read s.sp 16 8
  | 47 => s.spAligned = true ∧ read s.sp 48 8
  | 48 => s.spAligned = true ∧ write s.sp 64
  | 49 => s.spAligned = true
  | 50 => s.spAligned = true
  | 52 => s.spAligned = true ∧ read s.sp 88 8
  | 55 => s.spAligned = true ∧ read s.sp 16 8
  | 56 => s.spAligned = true ∧ read s.sp 48 8
  | 58 => s.spAligned = true ∧ read s.sp 56 8
  | 59 => read (r64 s .x1) 8 8
  | 61 => s.spAligned = true ∧ write s.sp 64
  | 63 => s.spAligned = true ∧ write s.sp 72
  | 64 => s.spAligned = true ∧ read s.sp 72 8
  | 65 => s.spAligned = true
  | 70 => s.spAligned = true ∧ read s.sp 16 8
  | 71 => s.spAligned = true
  | 72 => s.spAligned = true
  | 74 => s.spAligned = true ∧ read s.sp 16 8
  | 75 => s.spAligned = true ∧ read s.sp 48 8
  | 77 => s.spAligned = true ∧ read s.sp 96 8
  | 78 => write (r64 s .x4) 1464
  | 79 => s.spAligned = true ∧ read s.sp 56 8
  | 80 => read (r64 s .x1) 8 8
  | 84 => read (r64 s .x1) 16 8
  | 88 => write (r64 s .x4) 1464
  | 95 => write (r64 s .x4) 1480
  | 96 => read (r64 s .x1) 16 8
  | 99 => s.spAligned = true ∧ read s.sp 88 8
  | 100 => s.spAligned = true ∧ write s.sp 64
  | 102 => s.spAligned = true ∧ read s.sp 48 8
  | 103 => s.spAligned = true ∧ write s.sp 240
  | 105 => s.spAligned = true ∧ write s.sp 248
  | 106 => read (r64 s .x5) 0 8
  | 109 => s.spAligned = true ∧ write s.sp 224
  | 111 => s.spAligned = true ∧ write s.sp 232
  | 112 => read (r64 s .x4) 1480 8
  | 115 => s.spAligned = true ∧ write s.sp 88
  | 117 => read (r64 s .x3) 312 8
  | 118 => s.spAligned = true ∧ write s.sp 72
  | 119 => read (r64 s .x3) 288 8
  | 120 => s.spAligned = true ∧ write s.sp 80
  | 121 => s.spAligned = true ∧ read s.sp 48 8
  | 122 => s.spAligned = true ∧ write s.sp 96
  | 124 => s.spAligned = true ∧ write s.sp 104
  | 125 => read (r64 s .x4) 1528 8
  | 126 => s.spAligned = true ∧ write s.sp 176
  | 127 => read (r64 s .x4) 1544 8
  | 128 => s.spAligned = true ∧ write s.sp 184
  | 129 => read (r64 s .x3) 24 8
  | 130 => s.spAligned = true ∧ write s.sp 128
  | 131 => read (r64 s .x3) 96 8
  | 132 => s.spAligned = true ∧ write s.sp 136
  | 133 => read (r64 s .x3) 104 8
  | 134 => s.spAligned = true ∧ write s.sp 144
  | 135 => read (r64 s .x3) 0 8
  | 138 => s.spAligned = true ∧ write s.sp 152
  | 140 => s.spAligned = true ∧ write s.sp 192
  | 141 => read (r64 s .x3) 120 8
  | 142 => s.spAligned = true ∧ write s.sp 168
  | 143 => read (r64 s .x0) 1312 8
  | 150 => s.spAligned = true ∧ write s.sp 104
  | 151 => read (r64 s .x3) 112 8
  | 152 => s.spAligned = true ∧ write s.sp 160
  | 154 => s.spAligned = true ∧ write s.sp 112
  | 161 => s.spAligned = true ∧ write s.sp 112
  | 163 => s.spAligned = true ∧ write s.sp 120
  | 164 => read (r64 s .x3) 32 8
  | 168 => read (r64 s .x3) 56 8
  | 173 => read (r64 s .x0) 1328 8
  | 175 => s.spAligned = true ∧ write s.sp 120
  | 177 => read (r64 s .x6) 80 8
  | 178 => s.spAligned = true ∧ write s.sp 200
  | 179 => read (r64 s .x6) 88 8
  | 180 => s.spAligned = true ∧ write s.sp 208
  | 181 => read (r64 s .x6) 72 8
  | 182 => s.spAligned = true ∧ write s.sp 216
  | 183 => s.spAligned = true
  | 184 => s.spAligned = true ∧ read s.sp 24 8
  | 187 => s.spAligned = true ∧ read s.sp 16 8
  | 188 => s.spAligned = true ∧ read s.sp 56 8
  | 189 => s.spAligned = true ∧ read s.sp 24 8
  | 190 => s.spAligned = true ∧ read s.sp 32 8
  | 193 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 256
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x2
  | 4 => store s.sp 32 .x3
  | 5 => store s.sp 56 .x1
  | 6 => load .x4 (r64 s .x1) 0
  | 7 => store s.sp 48 .x4
  | 8 => load .x5 (r64 s .x1) 16
  | 9 => write .x6 1
  | 10 => write .x6 ((r64 s .x6) <<< 20)
  | 11 => write .x6 ((r64 s .x6) + 1)
  | 12 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next
  | 13 => if s.pstate.c then s.setPC (base+748) else s.setPC next
  | 14 => load .x6 (r64 s .x1) 8
  | 15 => write .x6 ((r64 s .x6) >>> 31)
  | 16 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 17 => if !s.pstate.z then s.setPC (base+748) else s.setPC next
  | 18 => load .x6 (r64 s .x1) 8
  | 19 => write .x6 ((r64 s .x6) &&& 7)
  | 20 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 7)).setPC next
  | 21 => if s.pstate.z then s.setPC (base+748) else s.setPC next
  | 22 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 23 => store (r64 s .x4) 1472 .x5
  | 24 => write .x7 18446744073709551615
  | 25 => store (r64 s .x4) 1464 .x7
  | 26 => write .x7 0
  | 27 => store (r64 s .x4) 1480 .x7
  | 28 => load .x5 (r64 s .x4) 1520
  | 29 => store s.sp 64 .x5
  | 30 => load .x5 (r64 s .x1) 8
  | 31 => write .x5 ((r64 s .x5) >>> 3)
  | 32 => store s.sp 72 .x5
  | 33 => write .x6 ((r64 s .x6) &&& 1)
  | 34 => store s.sp 80 .x6
  | 35 => write .x1 (s.sp + 64)
  | 36 => write .x2 (s.sp + 88)
  | 37 => (s.writeReg64 .lr next).setPC (base-79456)
  | 38 => load .x1 s.sp 56
  | 39 => load .x5 (r64 s .x1) 8
  | 40 => write .x5 ((r64 s .x5) &&& 7)
  | 41 => load .x4 s.sp 88
  | 42 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 43 => if !s.pstate.z then s.setPC (base+272) else s.setPC next
  | 44 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 45 => if !s.pstate.z then s.setPC (base+748) else s.setPC next
  | 46 => load .x0 s.sp 16
  | 47 => load .x4 s.sp 48
  | 48 => store s.sp 64 .x4
  | 49 => write .x1 (s.sp + 64)
  | 50 => write .x2 (s.sp + 88)
  | 51 => (s.writeReg64 .lr next).setPC (base-86496)
  | 52 => load .x4 s.sp 88
  | 53 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 54 => if !s.pstate.z then s.setPC (base+768) else s.setPC next
  | 55 => load .x0 s.sp 16
  | 56 => load .x4 s.sp 48
  | 57 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 58 => load .x1 s.sp 56
  | 59 => load .x5 (r64 s .x1) 8
  | 60 => write .x5 ((r64 s .x5) + 5)
  | 61 => store s.sp 64 .x5
  | 62 => write .x4 ((r64 s .x4) + 1632)
  | 63 => store s.sp 72 .x4
  | 64 => load .x0 s.sp 72
  | 65 => write .x1 (s.sp + 64)
  | 66 => (s.writeReg64 .lr next).setPC (base-79360)
  | 67 => s.setPC (base+768)
  | 68 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 69 => if s.pstate.z then s.setPC (base+768) else s.setPC next
  | 70 => load .x0 s.sp 16
  | 71 => write .x1 (s.sp + 88)
  | 72 => write .x2 (s.sp + 96)
  | 73 => (s.writeReg64 .lr next).setPC (base-86688)
  | 74 => load .x0 s.sp 16
  | 75 => load .x4 s.sp 48
  | 76 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 77 => load .x3 s.sp 96
  | 78 => store (r64 s .x4) 1464 .x3
  | 79 => load .x1 s.sp 56
  | 80 => load .x5 (r64 s .x1) 8
  | 81 => write .x5 ((r64 s .x5) &&& 7)
  | 82 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next
  | 83 => if s.pstate.c then s.setPC (base+360) else s.setPC next
  | 84 => load .x6 (r64 s .x1) 16
  | 85 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 86 => if !s.pstate.z then s.setPC (base+768) else s.setPC next
  | 87 => write .x6 18446744073709551615
  | 88 => store (r64 s .x4) 1464 .x6
  | 89 => s.setPC (base+768)
  | 90 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 5)).setPC next
  | 91 => if s.pstate.c then s.setPC (base+376) else s.setPC next
  | 92 => write .x6 4
  | 93 => s.setPC (base+380)
  | 94 => write .x6 8
  | 95 => store (r64 s .x4) 1480 .x6
  | 96 => load .x6 (r64 s .x1) 16
  | 97 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 98 => if !s.pstate.z then s.setPC (base+768) else s.setPC next
  | 99 => load .x5 s.sp 88
  | 100 => store s.sp 64 .x5
  | 101 => write .x5 ((r64 s .x5) + (r64 s .x0))
  | 102 => load .x6 s.sp 48
  | 103 => store s.sp 240 .x6
  | 104 => write .x6 1
  | 105 => store s.sp 248 .x6
  | 106 => load .x6 (r64 s .x5) 0
  | 107 => write .x6 ((r64 s .x6) <<< 32)
  | 108 => write .x6 ((r64 s .x6) ||| (r64 s .x3))
  | 109 => store s.sp 224 .x6
  | 110 => write .x6 7
  | 111 => store s.sp 232 .x6
  | 112 => load .x6 (r64 s .x4) 1480
  | 113 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 4)).setPC next
  | 114 => if s.pstate.z then s.setPC (base+732) else s.setPC next
  | 115 => store s.sp 88 .x3
  | 116 => write .x3 (r64 s .x5)
  | 117 => load .x6 (r64 s .x3) 312
  | 118 => store s.sp 72 .x6
  | 119 => load .x6 (r64 s .x3) 288
  | 120 => store s.sp 80 .x6
  | 121 => load .x6 s.sp 48
  | 122 => store s.sp 96 .x6
  | 123 => write .x6 ((r64 s .x6) + 1520)
  | 124 => store s.sp 104 .x6
  | 125 => load .x6 (r64 s .x4) 1528
  | 126 => store s.sp 176 .x6
  | 127 => load .x6 (r64 s .x4) 1544
  | 128 => store s.sp 184 .x6
  | 129 => load .x6 (r64 s .x3) 24
  | 130 => store s.sp 128 .x6
  | 131 => load .x6 (r64 s .x3) 96
  | 132 => store s.sp 136 .x6
  | 133 => load .x6 (r64 s .x3) 104
  | 134 => store s.sp 144 .x6
  | 135 => load .x6 (r64 s .x3) 0
  | 136 => write .x6 ((r64 s .x6) <<< 32)
  | 137 => write .x6 ((r64 s .x6) >>> 32)
  | 138 => store s.sp 152 .x6
  | 139 => write .x6 18446744073709551615
  | 140 => store s.sp 192 .x6
  | 141 => load .x7 (r64 s .x3) 120
  | 142 => store s.sp 168 .x7
  | 143 => load .x5 (r64 s .x0) 1312
  | 144 => (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next
  | 145 => if s.pstate.z then s.setPC (base+604) else s.setPC next
  | 146 => write .x6 368
  | 147 => write .x7 ((r64 s .x7) * (r64 s .x6))
  | 148 => write .x7 ((r64 s .x7) + (r64 s .x5))
  | 149 => write .x7 ((r64 s .x7) + 112)
  | 150 => store s.sp 104 .x7
  | 151 => load .x7 (r64 s .x3) 112
  | 152 => store s.sp 160 .x7
  | 153 => write .x6 0
  | 154 => store s.sp 112 .x6
  | 155 => (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next
  | 156 => if s.pstate.z then s.setPC (base+648) else s.setPC next
  | 157 => write .x6 368
  | 158 => write .x7 ((r64 s .x7) * (r64 s .x6))
  | 159 => write .x7 ((r64 s .x7) + (r64 s .x5))
  | 160 => write .x7 ((r64 s .x7) + 120)
  | 161 => store s.sp 112 .x7
  | 162 => write .x6 0
  | 163 => store s.sp 120 .x6
  | 164 => load .x6 (r64 s .x3) 32
  | 165 => write .x6 ((r64 s .x6) - 1)
  | 166 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 167 => if s.pstate.c then s.setPC (base+732) else s.setPC next
  | 168 => load .x6 (r64 s .x3) 56
  | 169 => (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next
  | 170 => if s.pstate.z then s.setPC (base+732) else s.setPC next
  | 171 => write .x7 184
  | 172 => write .x6 ((r64 s .x6) * (r64 s .x7))
  | 173 => load .x7 (r64 s .x0) 1328
  | 174 => write .x6 ((r64 s .x6) + (r64 s .x7))
  | 175 => store s.sp 120 .x6
  | 176 => write .x6 ((r64 s .x6) + (r64 s .x0))
  | 177 => load .x7 (r64 s .x6) 80
  | 178 => store s.sp 200 .x7
  | 179 => load .x7 (r64 s .x6) 88
  | 180 => store s.sp 208 .x7
  | 181 => load .x7 (r64 s .x6) 72
  | 182 => store s.sp 216 .x7
  | 183 => write .x1 (s.sp + 64)
  | 184 => load .x2 s.sp 24
  | 185 => (s.writeReg64 .lr next).setPC (base-10896)
  | 186 => s.setPC (base+768)
  | 187 => load .x0 s.sp 16
  | 188 => load .x1 s.sp 56
  | 189 => load .x2 s.sp 24
  | 190 => load .x3 s.sp 32
  | 191 => (s.writeReg64 .lr next).setPC (base-79312)
  | 192 => write .x0 0
  | 193 =>
    let restored := (s.writeReg64 .sp (address s.sp 256)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 194 => s.setPC (r64 s .lr)
  | _ => s

@[simp] theorem scalarAt0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base 4
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    let f := s.sp - 256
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
    load .x4 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base 32
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 48 .x4) := rfl

@[simp] theorem scalarAt8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base 36
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 16) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base 40
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 1) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base 44
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 20)) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base 48
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + 1)) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base 52
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base 56
    if s.pstate.c then s.setPC (base+748) else s.setPC next) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base 60
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base 64
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 31)) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base 68
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base 72
    if !s.pstate.z then s.setPC (base+748) else s.setPC next) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base 76
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base 80
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 7)) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base 84
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 7)).setPC next) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base 88
    if s.pstate.z then s.setPC (base+748) else s.setPC next) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base 92
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base 96
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1472 .x5) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base 100
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 18446744073709551615) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base 104
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1464 .x7) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 0) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1480 .x7) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x4) 1520) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 3)) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x5) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 1)) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x6) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 88)) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base 152
    (s.writeReg64 .lr next).setPC (base-79456)) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base 156
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 56) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base 160
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base 164
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 7)) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base 168
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 88) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base 172
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base 176
    if !s.pstate.z then s.setPC (base+272) else s.setPC next) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base 180
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base 184
    if !s.pstate.z then s.setPC (base+748) else s.setPC next) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base 188
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base 192
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base 196
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x4) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base 200
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base 204
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 88)) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base 208
    (s.writeReg64 .lr next).setPC (base-86496)) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base 212
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 88) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base 216
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base 220
    if !s.pstate.z then s.setPC (base+768) else s.setPC next) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base 224
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base 228
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base 232
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base 236
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 56) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base 240
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base 244
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 5)) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base 248
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base 252
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1632)) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base 256
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x4) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base 260
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 72) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base 264
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base 268
    (s.writeReg64 .lr next).setPC (base-79360)) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    s.setPC (base+768)) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base 276
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base 280
    if s.pstate.z then s.setPC (base+768) else s.setPC next) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base 284
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base 288
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 88)) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base 292
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 96)) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base 296
    (s.writeReg64 .lr next).setPC (base-86688)) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base 300
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base 304
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base 308
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base 312
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 96) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base 316
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1464 .x3) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base 320
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 56) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base 324
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base 328
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 7)) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base 332
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base 336
    if s.pstate.c then s.setPC (base+360) else s.setPC next) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base 340
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x1) 16) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base 344
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base 348
    if !s.pstate.z then s.setPC (base+768) else s.setPC next) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base 352
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 18446744073709551615) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base 356
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1464 .x6) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    s.setPC (base+768)) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base 364
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 5)).setPC next) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base 368
    if s.pstate.c then s.setPC (base+376) else s.setPC next) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base 372
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 4) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    s.setPC (base+380)) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base 380
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 8) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base 384
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1480 .x6) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base 388
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x1) 16) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base 392
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base 396
    if !s.pstate.z then s.setPC (base+768) else s.setPC next) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base 400
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 88) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base 404
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base 408
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base 412
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base 416
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 240 .x6) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base 420
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 1) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base 424
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 248 .x6) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base 428
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x5) 0) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base 432
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base 436
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) ||| (r64 s .x3))) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base 440
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 224 .x6) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base 444
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 7) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base 448
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 232 .x6) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base 452
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1480) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base 456
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 4)).setPC next) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base 460
    if s.pstate.z then s.setPC (base+732) else s.setPC next) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base 464
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 88 .x3) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base 468
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (r64 s .x5)) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base 472
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 312) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base 476
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x6) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base 480
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 288) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base 484
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x6) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base 488
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base 492
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x6) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base 496
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + 1520)) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base 500
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x6) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base 504
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1528) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base 508
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 176 .x6) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base 512
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1544) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base 516
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 184 .x6) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base 520
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 24) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base 524
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x6) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base 528
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 96) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base 532
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 136 .x6) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base 536
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 104) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base 540
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x6) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base 544
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 0) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base 548
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base 552
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 32)) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base 556
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 152 .x6) := rfl

@[simp] theorem scalarAt139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base 560
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 18446744073709551615) := rfl

@[simp] theorem scalarAt140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base 564
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 192 .x6) := rfl

@[simp] theorem scalarAt141 (base : Word) (s : State) : scalar base s 141 = (
    let next := address base 568
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x3) 120) := rfl

@[simp] theorem scalarAt142 (base : Word) (s : State) : scalar base s 142 = (
    let next := address base 572
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 168 .x7) := rfl

@[simp] theorem scalarAt143 (base : Word) (s : State) : scalar base s 143 = (
    let next := address base 576
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1312) := rfl

@[simp] theorem scalarAt144 (base : Word) (s : State) : scalar base s 144 = (
    let next := address base 580
    (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt145 (base : Word) (s : State) : scalar base s 145 = (
    let next := address base 584
    if s.pstate.z then s.setPC (base+604) else s.setPC next) := rfl

@[simp] theorem scalarAt146 (base : Word) (s : State) : scalar base s 146 = (
    let next := address base 588
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 368) := rfl

@[simp] theorem scalarAt147 (base : Word) (s : State) : scalar base s 147 = (
    let next := address base 592
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt148 (base : Word) (s : State) : scalar base s 148 = (
    let next := address base 596
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt149 (base : Word) (s : State) : scalar base s 149 = (
    let next := address base 600
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 112)) := rfl

@[simp] theorem scalarAt150 (base : Word) (s : State) : scalar base s 150 = (
    let next := address base 604
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x7) := rfl

@[simp] theorem scalarAt151 (base : Word) (s : State) : scalar base s 151 = (
    let next := address base 608
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x3) 112) := rfl

@[simp] theorem scalarAt152 (base : Word) (s : State) : scalar base s 152 = (
    let next := address base 612
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 160 .x7) := rfl

@[simp] theorem scalarAt153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base 616
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base 620
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x6) := rfl

@[simp] theorem scalarAt155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base 624
    (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base 628
    if s.pstate.z then s.setPC (base+648) else s.setPC next) := rfl

@[simp] theorem scalarAt157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base 632
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 368) := rfl

@[simp] theorem scalarAt158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base 636
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base 640
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base 644
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 120)) := rfl

@[simp] theorem scalarAt161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base 648
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x7) := rfl

@[simp] theorem scalarAt162 (base : Word) (s : State) : scalar base s 162 = (
    let next := address base 652
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt163 (base : Word) (s : State) : scalar base s 163 = (
    let next := address base 656
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt164 (base : Word) (s : State) : scalar base s 164 = (
    let next := address base 660
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 32) := rfl

@[simp] theorem scalarAt165 (base : Word) (s : State) : scalar base s 165 = (
    let next := address base 664
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt166 (base : Word) (s : State) : scalar base s 166 = (
    let next := address base 668
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt167 (base : Word) (s : State) : scalar base s 167 = (
    let next := address base 672
    if s.pstate.c then s.setPC (base+732) else s.setPC next) := rfl

@[simp] theorem scalarAt168 (base : Word) (s : State) : scalar base s 168 = (
    let next := address base 676
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 56) := rfl

@[simp] theorem scalarAt169 (base : Word) (s : State) : scalar base s 169 = (
    let next := address base 680
    (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt170 (base : Word) (s : State) : scalar base s 170 = (
    let next := address base 684
    if s.pstate.z then s.setPC (base+732) else s.setPC next) := rfl

@[simp] theorem scalarAt171 (base : Word) (s : State) : scalar base s 171 = (
    let next := address base 688
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 184) := rfl

@[simp] theorem scalarAt172 (base : Word) (s : State) : scalar base s 172 = (
    let next := address base 692
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt173 (base : Word) (s : State) : scalar base s 173 = (
    let next := address base 696
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x0) 1328) := rfl

@[simp] theorem scalarAt174 (base : Word) (s : State) : scalar base s 174 = (
    let next := address base 700
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt175 (base : Word) (s : State) : scalar base s 175 = (
    let next := address base 704
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt176 (base : Word) (s : State) : scalar base s 176 = (
    let next := address base 708
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt177 (base : Word) (s : State) : scalar base s 177 = (
    let next := address base 712
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 80) := rfl

@[simp] theorem scalarAt178 (base : Word) (s : State) : scalar base s 178 = (
    let next := address base 716
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 200 .x7) := rfl

@[simp] theorem scalarAt179 (base : Word) (s : State) : scalar base s 179 = (
    let next := address base 720
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 88) := rfl

@[simp] theorem scalarAt180 (base : Word) (s : State) : scalar base s 180 = (
    let next := address base 724
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 208 .x7) := rfl

@[simp] theorem scalarAt181 (base : Word) (s : State) : scalar base s 181 = (
    let next := address base 728
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 72) := rfl

@[simp] theorem scalarAt182 (base : Word) (s : State) : scalar base s 182 = (
    let next := address base 732
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 216 .x7) := rfl

@[simp] theorem scalarAt183 (base : Word) (s : State) : scalar base s 183 = (
    let next := address base 736
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt184 (base : Word) (s : State) : scalar base s 184 = (
    let next := address base 740
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x2 s.sp 24) := rfl

@[simp] theorem scalarAt185 (base : Word) (s : State) : scalar base s 185 = (
    let next := address base 744
    (s.writeReg64 .lr next).setPC (base-10896)) := rfl

@[simp] theorem scalarAt186 (base : Word) (s : State) : scalar base s 186 = (
    s.setPC (base+768)) := rfl

@[simp] theorem scalarAt187 (base : Word) (s : State) : scalar base s 187 = (
    let next := address base 752
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt188 (base : Word) (s : State) : scalar base s 188 = (
    let next := address base 756
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 56) := rfl

@[simp] theorem scalarAt189 (base : Word) (s : State) : scalar base s 189 = (
    let next := address base 760
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x2 s.sp 24) := rfl

@[simp] theorem scalarAt190 (base : Word) (s : State) : scalar base s 190 = (
    let next := address base 764
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 32) := rfl

@[simp] theorem scalarAt191 (base : Word) (s : State) : scalar base s 191 = (
    let next := address base 768
    (s.writeReg64 .lr next).setPC (base-79312)) := rfl

@[simp] theorem scalarAt192 (base : Word) (s : State) : scalar base s 192 = (
    let next := address base 772
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt193 (base : Word) (s : State) : scalar base s 193 = (
    let next := address base 776
    let restored := (s.writeReg64 .sp (address s.sp 256)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt194 (base : Word) (s : State) : scalar base s 194 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_mplex_frame_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138, scalarAt139, scalarAt140, scalarAt141, scalarAt142, scalarAt143, scalarAt144, scalarAt145, scalarAt146, scalarAt147, scalarAt148, scalarAt149, scalarAt150, scalarAt151, scalarAt152, scalarAt153, scalarAt154, scalarAt155, scalarAt156, scalarAt157, scalarAt158, scalarAt159, scalarAt160, scalarAt161, scalarAt162, scalarAt163, scalarAt164, scalarAt165, scalarAt166, scalarAt167, scalarAt168, scalarAt169, scalarAt170, scalarAt171, scalarAt172, scalarAt173, scalarAt174, scalarAt175, scalarAt176, scalarAt177, scalarAt178, scalarAt179, scalarAt180, scalarAt181, scalarAt182, scalarAt183, scalarAt184, scalarAt185, scalarAt186, scalarAt187, scalarAt188, scalarAt189, scalarAt190, scalarAt191, scalarAt192, scalarAt193, scalarAt194]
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


end Libp2p.MplexFrame.ARM64
