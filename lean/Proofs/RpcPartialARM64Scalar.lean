import Models.RpcPartialARM64
import Proofs.ShellSizeARM64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 496) 0 ∧ write (s.sp - 496) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => s.spAligned = true ∧ write s.sp 32
  | 5 => s.spAligned = true ∧ write s.sp 40
  | 6 => read (r64 s .x0) 1216 8
  | 9 => read (r64 s .x1) 0 8
  | 10 => read (r64 s .x0) 1328 8
  | 16 => read (r64 s .x4) 72 8
  | 20 => read (r64 s .x4) 0 8
  | 23 => s.spAligned = true ∧ write s.sp 48
  | 24 => read (r64 s .x1) 8 8
  | 25 => s.spAligned = true ∧ write s.sp 56
  | 26 => read (r64 s .x1) 16 8
  | 27 => s.spAligned = true ∧ write s.sp 64
  | 29 => s.spAligned = true ∧ write s.sp 72
  | 30 => s.spAligned = true ∧ write s.sp 80
  | 31 => s.spAligned = true ∧ write s.sp 88
  | 32 => s.spAligned = true ∧ write s.sp 96
  | 33 => s.spAligned = true ∧ write s.sp 104
  | 34 => s.spAligned = true ∧ write s.sp 112
  | 35 => s.spAligned = true ∧ write s.sp 120
  | 36 => s.spAligned = true ∧ write s.sp 128
  | 37 => s.spAligned = true ∧ write s.sp 136
  | 38 => s.spAligned = true ∧ read s.sp 16 8
  | 39 => s.spAligned = true ∧ read s.sp 56 8
  | 43 => s.spAligned = true ∧ write s.sp 144
  | 44 => s.spAligned = true ∧ read s.sp 64 8
  | 45 => s.spAligned = true ∧ write s.sp 152
  | 46 => s.spAligned = true
  | 48 => s.spAligned = true ∧ read s.sp 144 8
  | 53 => s.spAligned = true ∧ read s.sp 56 8
  | 54 => s.spAligned = true ∧ read s.sp 64 8
  | 55 => s.spAligned = true ∧ read s.sp 184 8
  | 57 => s.spAligned = true ∧ write s.sp 64
  | 59 => s.spAligned = true ∧ write s.sp 56
  | 60 => s.spAligned = true ∧ read s.sp 160 8
  | 63 => s.spAligned = true ∧ read s.sp 152 8
  | 64 => s.spAligned = true ∧ read s.sp 168 8
  | 66 => s.spAligned = true ∧ read s.sp 176 8
  | 75 => s.spAligned = true ∧ write s.sp 104
  | 76 => s.spAligned = true ∧ write s.sp 112
  | 78 => s.spAligned = true ∧ write s.sp 120
  | 79 => s.spAligned = true ∧ write s.sp 128
  | 81 => s.spAligned = true ∧ write s.sp 72
  | 82 => s.spAligned = true ∧ write s.sp 80
  | 84 => s.spAligned = true ∧ write s.sp 88
  | 85 => s.spAligned = true ∧ write s.sp 96
  | 87 => s.spAligned = true ∧ read s.sp 72 8
  | 90 => s.spAligned = true ∧ read s.sp 128 8
  | 95 => s.spAligned = true ∧ read s.sp 16 8
  | 96 => s.spAligned = true ∧ read s.sp 120 8
  | 98 => s.spAligned = true
  | 99 => s.spAligned = true ∧ write s.sp 192
  | 100 => s.mem.canRead (r64 s .x4) 1 = true
  | 101 => s.mem.canWrite (r64 s .x5) 1 = true
  | 107 => s.spAligned = true
  | 108 => s.spAligned = true
  | 109 => s.spAligned = true
  | 111 => s.spAligned = true ∧ read s.sp 16 8
  | 112 => s.spAligned = true
  | 113 => s.spAligned = true
  | 115 => s.spAligned = true ∧ read s.sp 464 8
  | 118 => s.spAligned = true ∧ read s.sp 16 8
  | 119 => s.spAligned = true ∧ read s.sp 24 8
  | 120 => read (r64 s .x1) 0 8
  | 121 => read (r64 s .x0) 1352 8
  | 125 => read (r64 s .x0) 1360 8
  | 128 => read (r64 s .x5) 0 8
  | 131 => s.spAligned = true ∧ write s.sp 136
  | 134 => read (r64 s .x0) 1344 8
  | 137 => read (r64 s .x4) 8 8
  | 142 => s.spAligned = true ∧ write s.sp 96
  | 143 => s.spAligned = true ∧ read s.sp 112 8
  | 144 => s.spAligned = true ∧ read s.sp 96 8
  | 148 => s.spAligned = true ∧ read s.sp 32 8
  | 149 => read (r64 s .x0) 8 8
  | 150 => read (r64 s .x0) 16 8
  | 153 => s.spAligned = true ∧ write s.sp 488
  | 154 => s.spAligned = true ∧ read s.sp 128 8
  | 157 => s.spAligned = true ∧ write s.sp 472
  | 159 => s.spAligned = true ∧ write s.sp 480
  | 160 => s.spAligned = true
  | 164 => s.spAligned = true ∧ read s.sp 488 8
  | 165 => s.spAligned = true ∧ read s.sp 48 8
  | 166 => write (r64 s .x4) 16
  | 167 => s.spAligned = true ∧ read s.sp 136 8
  | 168 => write (r64 s .x4) 24
  | 169 => s.spAligned = true ∧ read s.sp 128 8
  | 170 => write (r64 s .x4) 32
  | 171 => s.spAligned = true ∧ read s.sp 72 8
  | 172 => write (r64 s .x4) 40
  | 173 => s.spAligned = true ∧ read s.sp 80 8
  | 174 => write (r64 s .x4) 48
  | 175 => s.spAligned = true ∧ read s.sp 112 8
  | 176 => write (r64 s .x4) 64
  | 179 => s.spAligned = true ∧ read s.sp 104 8
  | 180 => write (r64 s .x4) 56
  | 181 => s.spAligned = true ∧ read s.sp 96 8
  | 182 => write (r64 s .x4) 80
  | 185 => s.spAligned = true ∧ read s.sp 88 8
  | 186 => write (r64 s .x4) 72
  | 189 => s.spAligned = true
  | 190 => s.spAligned = true ∧ read s.sp 128 8
  | 191 => s.mem.canRead (r64 s .x4) 1 = true
  | 192 => s.mem.canWrite (r64 s .x5) 1 = true
  | 201 => s.spAligned = true ∧ read s.sp 40 8
  | 202 => write (r64 s .x3) 0
  | 204 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 496
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x1
  | 4 => store s.sp 32 .x2
  | 5 => store s.sp 40 .x3
  | 6 => load .x4 (r64 s .x0) 1216
  | 7 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 8 => if s.pstate.z then s.setPC (base+800) else s.setPC next
  | 9 => load .x5 (r64 s .x1) 0
  | 10 => load .x4 (r64 s .x0) 1328
  | 11 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 12 => write .x6 (r64 s .x5)
  | 13 => write .x7 184
  | 14 => write .x6 ((r64 s .x6) * (r64 s .x7))
  | 15 => write .x4 ((r64 s .x4) + (r64 s .x6))
  | 16 => load .x7 (r64 s .x4) 72
  | 17 => write .x7 ((r64 s .x7) &&& 64)
  | 18 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next
  | 19 => if s.pstate.z then s.setPC (base+800) else s.setPC next
  | 20 => load .x6 (r64 s .x4) 0
  | 21 => write .x6 ((r64 s .x6) <<< 32)
  | 22 => write .x6 ((r64 s .x6) ||| (r64 s .x5))
  | 23 => store s.sp 48 .x6
  | 24 => load .x4 (r64 s .x1) 8
  | 25 => store s.sp 56 .x4
  | 26 => load .x5 (r64 s .x1) 16
  | 27 => store s.sp 64 .x5
  | 28 => write .x6 0
  | 29 => store s.sp 72 .x6
  | 30 => store s.sp 80 .x6
  | 31 => store s.sp 88 .x6
  | 32 => store s.sp 96 .x6
  | 33 => store s.sp 104 .x6
  | 34 => store s.sp 112 .x6
  | 35 => store s.sp 120 .x6
  | 36 => store s.sp 128 .x6
  | 37 => store s.sp 136 .x6
  | 38 => load .x0 s.sp 16
  | 39 => load .x4 s.sp 56
  | 40 => write .x0 ((r64 s .x0) + (r64 s .x4))
  | 41 => write .x0 ((r64 s .x0) &&& 18446744073709551608)
  | 42 => write .x4 ((r64 s .x4) &&& 7)
  | 43 => store s.sp 144 .x4
  | 44 => load .x5 s.sp 64
  | 45 => store s.sp 152 .x5
  | 46 => write .x1 (s.sp + 144)
  | 47 => (s.writeReg64 .lr next).setPC (base-31712)
  | 48 => load .x4 s.sp 144
  | 49 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 50 => if s.pstate.z then s.setPC (base+348) else s.setPC next
  | 51 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next
  | 52 => if !s.pstate.z then s.setPC (base+800) else s.setPC next
  | 53 => load .x4 s.sp 56
  | 54 => load .x5 s.sp 64
  | 55 => load .x6 s.sp 184
  | 56 => write .x5 ((r64 s .x5) - (r64 s .x6))
  | 57 => store s.sp 64 .x5
  | 58 => write .x6 ((r64 s .x6) + (r64 s .x4))
  | 59 => store s.sp 56 .x6
  | 60 => load .x5 s.sp 160
  | 61 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next
  | 62 => if !s.pstate.z then s.setPC (base+152) else s.setPC next
  | 63 => load .x5 s.sp 152
  | 64 => load .x6 s.sp 168
  | 65 => write .x4 ((r64 s .x4) + (r64 s .x6))
  | 66 => load .x7 s.sp 176
  | 67 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 68 => if s.pstate.z then s.setPC (base+312) else s.setPC next
  | 69 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next
  | 70 => if s.pstate.z then s.setPC (base+324) else s.setPC next
  | 71 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next
  | 72 => if s.pstate.z then s.setPC (base+336) else s.setPC next
  | 73 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next
  | 74 => if !s.pstate.z then s.setPC (base+152) else s.setPC next
  | 75 => store s.sp 104 .x4
  | 76 => store s.sp 112 .x7
  | 77 => s.setPC (base+152)
  | 78 => store s.sp 120 .x4
  | 79 => store s.sp 128 .x7
  | 80 => s.setPC (base+152)
  | 81 => store s.sp 72 .x4
  | 82 => store s.sp 80 .x7
  | 83 => s.setPC (base+152)
  | 84 => store s.sp 88 .x4
  | 85 => store s.sp 96 .x7
  | 86 => s.setPC (base+152)
  | 87 => load .x5 s.sp 72
  | 88 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 89 => if s.pstate.z then s.setPC (base+800) else s.setPC next
  | 90 => load .x6 s.sp 128
  | 91 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 92 => if s.pstate.z then s.setPC (base+800) else s.setPC next
  | 93 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 257)).setPC next
  | 94 => if s.pstate.c then s.setPC (base+800) else s.setPC next
  | 95 => load .x4 s.sp 16
  | 96 => load .x5 s.sp 120
  | 97 => write .x4 ((r64 s .x4) + (r64 s .x5))
  | 98 => write .x5 (s.sp + 208)
  | 99 => store s.sp 192 .x6
  | 100 => write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)
  | 101 => (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next
  | 102 => write .x4 ((r64 s .x4) + 1)
  | 103 => write .x5 ((r64 s .x5) + 1)
  | 104 => write .x6 ((r64 s .x6) - 1)
  | 105 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 106 => if !s.pstate.z then s.setPC (base+400) else s.setPC next
  | 107 => write .x0 (s.sp + 208)
  | 108 => write .x1 (s.sp + 192)
  | 109 => write .x2 (s.sp + 200)
  | 110 => (s.writeReg64 .lr next).setPC (base-114320)
  | 111 => load .x0 s.sp 16
  | 112 => write .x1 (s.sp + 192)
  | 113 => write .x2 (s.sp + 464)
  | 114 => (s.writeReg64 .lr next).setPC (base-67696)
  | 115 => load .x4 s.sp 464
  | 116 => (s.setPState (AddWithCarry64 (r64 s .x4) 1 false).2).setPC next
  | 117 => if s.pstate.z then s.setPC (base+564) else s.setPC next
  | 118 => load .x0 s.sp 16
  | 119 => load .x1 s.sp 24
  | 120 => load .x5 (r64 s .x1) 0
  | 121 => load .x6 (r64 s .x0) 1352
  | 122 => write .x5 ((r64 s .x5) * (r64 s .x6))
  | 123 => write .x5 ((r64 s .x5) + (r64 s .x4))
  | 124 => write .x5 ((r64 s .x5) <<< 6)
  | 125 => load .x6 (r64 s .x0) 1360
  | 126 => write .x5 ((r64 s .x5) + (r64 s .x6))
  | 127 => write .x5 ((r64 s .x5) + (r64 s .x0))
  | 128 => load .x6 (r64 s .x5) 0
  | 129 => write .x6 ((r64 s .x6) >>> 3)
  | 130 => write .x6 ((r64 s .x6) &&& 3)
  | 131 => store s.sp 136 .x6
  | 132 => write .x7 456
  | 133 => write .x4 ((r64 s .x4) * (r64 s .x7))
  | 134 => load .x5 (r64 s .x0) 1344
  | 135 => write .x4 ((r64 s .x4) + (r64 s .x5))
  | 136 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 137 => load .x5 (r64 s .x4) 8
  | 138 => write .x5 ((r64 s .x5) &&& 4)
  | 139 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 140 => if !s.pstate.z then s.setPC (base+572) else s.setPC next
  | 141 => write .x6 0
  | 142 => store s.sp 96 .x6
  | 143 => load .x4 s.sp 112
  | 144 => load .x5 s.sp 96
  | 145 => write .x4 ((r64 s .x4) ||| (r64 s .x5))
  | 146 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 147 => if s.pstate.z then s.setPC (base+800) else s.setPC next
  | 148 => load .x0 s.sp 32
  | 149 => load .x4 (r64 s .x0) 8
  | 150 => load .x5 (r64 s .x0) 16
  | 151 => write .x4 ((r64 s .x4) + (r64 s .x5))
  | 152 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 153 => store s.sp 488 .x4
  | 154 => load .x4 s.sp 128
  | 155 => write .x4 ((r64 s .x4) + 95)
  | 156 => write .x4 ((r64 s .x4) &&& 18446744073709551608)
  | 157 => store s.sp 472 .x4
  | 158 => write .x6 20
  | 159 => store s.sp 480 .x6
  | 160 => write .x1 (s.sp + 472)
  | 161 => (s.writeReg64 .lr next).setPC (base-113088)
  | 162 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 163 => if !s.pstate.z then s.setPC (base+816) else s.setPC next
  | 164 => load .x4 s.sp 488
  | 165 => load .x6 s.sp 48
  | 166 => store (r64 s .x4) 16 .x6
  | 167 => load .x6 s.sp 136
  | 168 => store (r64 s .x4) 24 .x6
  | 169 => load .x6 s.sp 128
  | 170 => store (r64 s .x4) 32 .x6
  | 171 => load .x6 s.sp 72
  | 172 => store (r64 s .x4) 40 .x6
  | 173 => load .x6 s.sp 80
  | 174 => store (r64 s .x4) 48 .x6
  | 175 => load .x6 s.sp 112
  | 176 => store (r64 s .x4) 64 .x6
  | 177 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 178 => if s.pstate.z then s.setPC (base+724) else s.setPC next
  | 179 => load .x7 s.sp 104
  | 180 => store (r64 s .x4) 56 .x7
  | 181 => load .x6 s.sp 96
  | 182 => store (r64 s .x4) 80 .x6
  | 183 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 184 => if s.pstate.z then s.setPC (base+748) else s.setPC next
  | 185 => load .x7 s.sp 88
  | 186 => store (r64 s .x4) 72 .x7
  | 187 => write .x5 (r64 s .x4)
  | 188 => write .x5 ((r64 s .x5) + 88)
  | 189 => write .x4 (s.sp + 208)
  | 190 => load .x6 s.sp 128
  | 191 => write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)
  | 192 => (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next
  | 193 => write .x4 ((r64 s .x4) + 1)
  | 194 => write .x5 ((r64 s .x5) + 1)
  | 195 => write .x6 ((r64 s .x6) - 1)
  | 196 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 197 => if !s.pstate.z then s.setPC (base+764) else s.setPC next
  | 198 => write .x6 1
  | 199 => s.setPC (base+804)
  | 200 => write .x6 0
  | 201 => load .x3 s.sp 40
  | 202 => store (r64 s .x3) 0 .x6
  | 203 => write .x0 0
  | 204 =>
    let restored := (s.writeReg64 .sp (address s.sp 496)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 205 => s.setPC (r64 s .lr)
  | _ => s

@[simp] theorem scalarAt0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base 4
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    let f := s.sp - 496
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
    store s.sp 24 .x1) := rfl

@[simp] theorem scalarAt4 (base : Word) (s : State) : scalar base s 4 = (
    let next := address base 20
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 32 .x2) := rfl

@[simp] theorem scalarAt5 (base : Word) (s : State) : scalar base s 5 = (
    let next := address base 24
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 40 .x3) := rfl

@[simp] theorem scalarAt6 (base : Word) (s : State) : scalar base s 6 = (
    let next := address base 28
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 1216) := rfl

@[simp] theorem scalarAt7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base 32
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base 36
    if s.pstate.z then s.setPC (base+800) else s.setPC next) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base 40
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base 44
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 1328) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base 48
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base 52
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x5)) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base 56
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 184) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base 60
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base 64
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base 68
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x4) 72) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base 72
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) &&& 64)) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base 76
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base 80
    if s.pstate.z then s.setPC (base+800) else s.setPC next) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base 84
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 0) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base 88
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base 92
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base 96
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 48 .x6) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base 100
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base 104
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x4) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 16) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x6) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x6) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 88 .x6) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x6) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x6) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x6) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x6) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base 152
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 136 .x6) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base 156
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base 160
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base 164
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base 168
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base 172
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) &&& 7)) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base 176
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x4) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base 180
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 64) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base 184
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 152 .x5) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base 188
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 144)) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base 192
    (s.writeReg64 .lr next).setPC (base-31712)) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base 196
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 144) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base 200
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base 204
    if s.pstate.z then s.setPC (base+348) else s.setPC next) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base 208
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base 212
    if !s.pstate.z then s.setPC (base+800) else s.setPC next) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base 216
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base 220
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 64) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base 224
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 184) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base 228
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) - (r64 s .x6))) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base 232
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base 236
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base 240
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x6) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base 244
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 160) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base 248
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base 252
    if !s.pstate.z then s.setPC (base+152) else s.setPC next) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base 256
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 152) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base 260
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 168) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base 264
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base 268
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 176) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base 272
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base 276
    if s.pstate.z then s.setPC (base+312) else s.setPC next) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base 280
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base 284
    if s.pstate.z then s.setPC (base+324) else s.setPC next) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base 288
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base 292
    if s.pstate.z then s.setPC (base+336) else s.setPC next) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base 296
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base 300
    if !s.pstate.z then s.setPC (base+152) else s.setPC next) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base 304
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x4) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base 308
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x7) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    s.setPC (base+152)) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base 316
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x4) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base 320
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x7) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    s.setPC (base+152)) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base 328
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x4) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base 332
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x7) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    s.setPC (base+152)) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base 340
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 88 .x4) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base 344
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x7) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    s.setPC (base+152)) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base 352
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 72) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base 356
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base 360
    if s.pstate.z then s.setPC (base+800) else s.setPC next) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base 364
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base 368
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base 372
    if s.pstate.z then s.setPC (base+800) else s.setPC next) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base 376
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 257)).setPC next) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base 380
    if s.pstate.c then s.setPC (base+800) else s.setPC next) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base 384
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 16) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base 388
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 120) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base 392
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base 396
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (s.sp + 208)) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base 400
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 192 .x6) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base 404
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base 408
    (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base 412
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base 416
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base 420
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base 424
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base 428
    if !s.pstate.z then s.setPC (base+400) else s.setPC next) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base 432
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (s.sp + 208)) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base 436
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 192)) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base 440
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 200)) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base 444
    (s.writeReg64 .lr next).setPC (base-114320)) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base 448
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base 452
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 192)) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base 456
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 464)) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base 460
    (s.writeReg64 .lr next).setPC (base-67696)) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base 464
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 464) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base 468
    (s.setPState (AddWithCarry64 (r64 s .x4) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base 472
    if s.pstate.z then s.setPC (base+564) else s.setPC next) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base 476
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base 480
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 24) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base 484
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base 488
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1352) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base 492
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base 496
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base 500
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 6)) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base 504
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1360) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base 508
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base 512
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base 516
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x5) 0) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base 520
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 3)) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base 524
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 3)) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base 528
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 136 .x6) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base 532
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 456) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base 536
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base 540
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1344) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base 544
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base 548
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base 552
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x4) 8) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base 556
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 4)) := rfl

@[simp] theorem scalarAt139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base 560
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base 564
    if !s.pstate.z then s.setPC (base+572) else s.setPC next) := rfl

@[simp] theorem scalarAt141 (base : Word) (s : State) : scalar base s 141 = (
    let next := address base 568
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt142 (base : Word) (s : State) : scalar base s 142 = (
    let next := address base 572
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x6) := rfl

@[simp] theorem scalarAt143 (base : Word) (s : State) : scalar base s 143 = (
    let next := address base 576
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 112) := rfl

@[simp] theorem scalarAt144 (base : Word) (s : State) : scalar base s 144 = (
    let next := address base 580
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 96) := rfl

@[simp] theorem scalarAt145 (base : Word) (s : State) : scalar base s 145 = (
    let next := address base 584
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt146 (base : Word) (s : State) : scalar base s 146 = (
    let next := address base 588
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt147 (base : Word) (s : State) : scalar base s 147 = (
    let next := address base 592
    if s.pstate.z then s.setPC (base+800) else s.setPC next) := rfl

@[simp] theorem scalarAt148 (base : Word) (s : State) : scalar base s 148 = (
    let next := address base 596
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 32) := rfl

@[simp] theorem scalarAt149 (base : Word) (s : State) : scalar base s 149 = (
    let next := address base 600
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 8) := rfl

@[simp] theorem scalarAt150 (base : Word) (s : State) : scalar base s 150 = (
    let next := address base 604
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 16) := rfl

@[simp] theorem scalarAt151 (base : Word) (s : State) : scalar base s 151 = (
    let next := address base 608
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt152 (base : Word) (s : State) : scalar base s 152 = (
    let next := address base 612
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base 616
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 488 .x4) := rfl

@[simp] theorem scalarAt154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base 620
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 128) := rfl

@[simp] theorem scalarAt155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base 624
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 95)) := rfl

@[simp] theorem scalarAt156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base 628
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base 632
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 472 .x4) := rfl

@[simp] theorem scalarAt158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base 636
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 20) := rfl

@[simp] theorem scalarAt159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base 640
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 480 .x6) := rfl

@[simp] theorem scalarAt160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base 644
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 472)) := rfl

@[simp] theorem scalarAt161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base 648
    (s.writeReg64 .lr next).setPC (base-113088)) := rfl

@[simp] theorem scalarAt162 (base : Word) (s : State) : scalar base s 162 = (
    let next := address base 652
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next) := rfl

@[simp] theorem scalarAt163 (base : Word) (s : State) : scalar base s 163 = (
    let next := address base 656
    if !s.pstate.z then s.setPC (base+816) else s.setPC next) := rfl

@[simp] theorem scalarAt164 (base : Word) (s : State) : scalar base s 164 = (
    let next := address base 660
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 488) := rfl

@[simp] theorem scalarAt165 (base : Word) (s : State) : scalar base s 165 = (
    let next := address base 664
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt166 (base : Word) (s : State) : scalar base s 166 = (
    let next := address base 668
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 16 .x6) := rfl

@[simp] theorem scalarAt167 (base : Word) (s : State) : scalar base s 167 = (
    let next := address base 672
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 136) := rfl

@[simp] theorem scalarAt168 (base : Word) (s : State) : scalar base s 168 = (
    let next := address base 676
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 24 .x6) := rfl

@[simp] theorem scalarAt169 (base : Word) (s : State) : scalar base s 169 = (
    let next := address base 680
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt170 (base : Word) (s : State) : scalar base s 170 = (
    let next := address base 684
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 32 .x6) := rfl

@[simp] theorem scalarAt171 (base : Word) (s : State) : scalar base s 171 = (
    let next := address base 688
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 72) := rfl

@[simp] theorem scalarAt172 (base : Word) (s : State) : scalar base s 172 = (
    let next := address base 692
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 40 .x6) := rfl

@[simp] theorem scalarAt173 (base : Word) (s : State) : scalar base s 173 = (
    let next := address base 696
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 80) := rfl

@[simp] theorem scalarAt174 (base : Word) (s : State) : scalar base s 174 = (
    let next := address base 700
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 48 .x6) := rfl

@[simp] theorem scalarAt175 (base : Word) (s : State) : scalar base s 175 = (
    let next := address base 704
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 112) := rfl

@[simp] theorem scalarAt176 (base : Word) (s : State) : scalar base s 176 = (
    let next := address base 708
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 64 .x6) := rfl

@[simp] theorem scalarAt177 (base : Word) (s : State) : scalar base s 177 = (
    let next := address base 712
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt178 (base : Word) (s : State) : scalar base s 178 = (
    let next := address base 716
    if s.pstate.z then s.setPC (base+724) else s.setPC next) := rfl

@[simp] theorem scalarAt179 (base : Word) (s : State) : scalar base s 179 = (
    let next := address base 720
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 104) := rfl

@[simp] theorem scalarAt180 (base : Word) (s : State) : scalar base s 180 = (
    let next := address base 724
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 56 .x7) := rfl

@[simp] theorem scalarAt181 (base : Word) (s : State) : scalar base s 181 = (
    let next := address base 728
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 96) := rfl

@[simp] theorem scalarAt182 (base : Word) (s : State) : scalar base s 182 = (
    let next := address base 732
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 80 .x6) := rfl

@[simp] theorem scalarAt183 (base : Word) (s : State) : scalar base s 183 = (
    let next := address base 736
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt184 (base : Word) (s : State) : scalar base s 184 = (
    let next := address base 740
    if s.pstate.z then s.setPC (base+748) else s.setPC next) := rfl

@[simp] theorem scalarAt185 (base : Word) (s : State) : scalar base s 185 = (
    let next := address base 744
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 88) := rfl

@[simp] theorem scalarAt186 (base : Word) (s : State) : scalar base s 186 = (
    let next := address base 748
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 72 .x7) := rfl

@[simp] theorem scalarAt187 (base : Word) (s : State) : scalar base s 187 = (
    let next := address base 752
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x4)) := rfl

@[simp] theorem scalarAt188 (base : Word) (s : State) : scalar base s 188 = (
    let next := address base 756
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 88)) := rfl

@[simp] theorem scalarAt189 (base : Word) (s : State) : scalar base s 189 = (
    let next := address base 760
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (s.sp + 208)) := rfl

@[simp] theorem scalarAt190 (base : Word) (s : State) : scalar base s 190 = (
    let next := address base 764
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt191 (base : Word) (s : State) : scalar base s 191 = (
    let next := address base 768
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)) := rfl

@[simp] theorem scalarAt192 (base : Word) (s : State) : scalar base s 192 = (
    let next := address base 772
    (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next) := rfl

@[simp] theorem scalarAt193 (base : Word) (s : State) : scalar base s 193 = (
    let next := address base 776
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt194 (base : Word) (s : State) : scalar base s 194 = (
    let next := address base 780
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt195 (base : Word) (s : State) : scalar base s 195 = (
    let next := address base 784
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt196 (base : Word) (s : State) : scalar base s 196 = (
    let next := address base 788
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt197 (base : Word) (s : State) : scalar base s 197 = (
    let next := address base 792
    if !s.pstate.z then s.setPC (base+764) else s.setPC next) := rfl

@[simp] theorem scalarAt198 (base : Word) (s : State) : scalar base s 198 = (
    let next := address base 796
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 1) := rfl

@[simp] theorem scalarAt199 (base : Word) (s : State) : scalar base s 199 = (
    s.setPC (base+804)) := rfl

@[simp] theorem scalarAt200 (base : Word) (s : State) : scalar base s 200 = (
    let next := address base 804
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt201 (base : Word) (s : State) : scalar base s 201 = (
    let next := address base 808
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 40) := rfl

@[simp] theorem scalarAt202 (base : Word) (s : State) : scalar base s 202 = (
    let next := address base 812
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x3) 0 .x6) := rfl

@[simp] theorem scalarAt203 (base : Word) (s : State) : scalar base s 203 = (
    let next := address base 816
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt204 (base : Word) (s : State) : scalar base s 204 = (
    let next := address base 820
    let restored := (s.writeReg64 .sp (address s.sp 496)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt205 (base : Word) (s : State) : scalar base s 205 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_rpc_partial_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138, scalarAt139, scalarAt140, scalarAt141, scalarAt142, scalarAt143, scalarAt144, scalarAt145, scalarAt146, scalarAt147, scalarAt148, scalarAt149, scalarAt150, scalarAt151, scalarAt152, scalarAt153, scalarAt154, scalarAt155, scalarAt156, scalarAt157, scalarAt158, scalarAt159, scalarAt160, scalarAt161, scalarAt162, scalarAt163, scalarAt164, scalarAt165, scalarAt166, scalarAt167, scalarAt168, scalarAt169, scalarAt170, scalarAt171, scalarAt172, scalarAt173, scalarAt174, scalarAt175, scalarAt176, scalarAt177, scalarAt178, scalarAt179, scalarAt180, scalarAt181, scalarAt182, scalarAt183, scalarAt184, scalarAt185, scalarAt186, scalarAt187, scalarAt188, scalarAt189, scalarAt190, scalarAt191, scalarAt192, scalarAt193, scalarAt194, scalarAt195, scalarAt196, scalarAt197, scalarAt198, scalarAt199, scalarAt200, scalarAt201, scalarAt202, scalarAt203, scalarAt204, scalarAt205]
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


end Libp2p.RpcPartial.ARM64
