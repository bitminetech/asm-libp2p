import Models.YamuxFrameARM64
import Proofs.ShellSizeARM64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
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
  | 9 => read (r64 s .x4) 1432 8
  | 17 => s.spAligned = true ∧ write s.sp 104
  | 26 => s.spAligned = true ∧ write s.sp 112
  | 44 => s.spAligned = true ∧ write s.sp 72
  | 45 => read (r64 s .x4) 1440 8
  | 63 => s.spAligned = true ∧ write s.sp 40
  | 64 => s.spAligned = true ∧ read s.sp 104 8
  | 69 => s.spAligned = true ∧ read s.sp 72 8
  | 72 => s.spAligned = true ∧ read s.sp 48 8
  | 73 => s.spAligned = true ∧ write s.sp 64
  | 74 => s.spAligned = true ∧ read s.sp 112 8
  | 78 => s.spAligned = true ∧ write s.sp 80
  | 79 => s.spAligned = true
  | 80 => s.spAligned = true
  | 82 => s.spAligned = true ∧ read s.sp 88 8
  | 85 => s.spAligned = true ∧ read s.sp 16 8
  | 86 => s.spAligned = true ∧ read s.sp 48 8
  | 88 => s.spAligned = true ∧ read s.sp 112 8
  | 89 => write (r64 s .x4) 1480
  | 92 => s.spAligned = true
  | 93 => s.spAligned = true
  | 95 => s.spAligned = true ∧ read s.sp 16 8
  | 96 => s.spAligned = true ∧ read s.sp 48 8
  | 98 => s.spAligned = true ∧ read s.sp 96 8
  | 99 => write (r64 s .x4) 1464
  | 100 => s.spAligned = true ∧ read s.sp 88 8
  | 102 => s.spAligned = true ∧ read s.sp 40 8
  | 103 => s.spAligned = true ∧ read s.sp 104 8
  | 106 => read (r64 s .x5) 72 8
  | 110 => write (r64 s .x4) 1472
  | 114 => read (r64 s .x5) 64 8
  | 116 => write (r64 s .x5) 64
  | 117 => s.spAligned = true ∧ read s.sp 88 8
  | 118 => s.spAligned = true ∧ write s.sp 64
  | 120 => s.spAligned = true ∧ read s.sp 48 8
  | 121 => s.spAligned = true ∧ write s.sp 240
  | 123 => s.spAligned = true ∧ write s.sp 248
  | 124 => read (r64 s .x5) 0 8
  | 127 => s.spAligned = true ∧ write s.sp 224
  | 129 => s.spAligned = true ∧ write s.sp 232
  | 130 => read (r64 s .x4) 1480 8
  | 134 => s.spAligned = true ∧ write s.sp 88
  | 136 => read (r64 s .x3) 312 8
  | 137 => s.spAligned = true ∧ write s.sp 72
  | 138 => read (r64 s .x3) 288 8
  | 139 => s.spAligned = true ∧ write s.sp 80
  | 140 => s.spAligned = true ∧ read s.sp 48 8
  | 141 => s.spAligned = true ∧ write s.sp 96
  | 143 => s.spAligned = true ∧ write s.sp 104
  | 144 => read (r64 s .x4) 1528 8
  | 145 => s.spAligned = true ∧ write s.sp 176
  | 146 => read (r64 s .x4) 1544 8
  | 147 => s.spAligned = true ∧ write s.sp 184
  | 148 => read (r64 s .x3) 24 8
  | 149 => s.spAligned = true ∧ write s.sp 128
  | 150 => read (r64 s .x3) 96 8
  | 151 => s.spAligned = true ∧ write s.sp 136
  | 152 => read (r64 s .x3) 104 8
  | 153 => s.spAligned = true ∧ write s.sp 144
  | 154 => read (r64 s .x3) 0 8
  | 157 => s.spAligned = true ∧ write s.sp 152
  | 159 => s.spAligned = true ∧ write s.sp 192
  | 160 => read (r64 s .x3) 120 8
  | 161 => s.spAligned = true ∧ write s.sp 168
  | 162 => read (r64 s .x0) 1312 8
  | 169 => s.spAligned = true ∧ write s.sp 104
  | 170 => read (r64 s .x3) 112 8
  | 171 => s.spAligned = true ∧ write s.sp 160
  | 173 => s.spAligned = true ∧ write s.sp 112
  | 180 => s.spAligned = true ∧ write s.sp 112
  | 182 => s.spAligned = true ∧ write s.sp 120
  | 183 => read (r64 s .x3) 32 8
  | 187 => read (r64 s .x3) 56 8
  | 192 => read (r64 s .x0) 1328 8
  | 194 => s.spAligned = true ∧ write s.sp 120
  | 196 => read (r64 s .x6) 80 8
  | 197 => s.spAligned = true ∧ write s.sp 200
  | 198 => read (r64 s .x6) 88 8
  | 199 => s.spAligned = true ∧ write s.sp 208
  | 200 => read (r64 s .x6) 72 8
  | 201 => s.spAligned = true ∧ write s.sp 216
  | 202 => s.spAligned = true
  | 203 => s.spAligned = true ∧ read s.sp 24 8
  | 207 => write (r64 s .x4) 1464
  | 208 => s.spAligned = true ∧ read s.sp 104 8
  | 211 => s.spAligned = true ∧ read s.sp 40 8
  | 212 => write (r64 s .x4) 1472
  | 214 => s.spAligned = true ∧ read s.sp 112 8
  | 218 => read (r64 s .x4) 1496 8
  | 225 => read (r64 s .x4) 1504 8
  | 229 => write (r64 s .x4) 1504
  | 231 => read (r64 s .x4) 1504 8
  | 236 => write (r64 s .x4) 1504
  | 240 => read (r64 s .x4) 1512 8
  | 244 => write (r64 s .x4) 1512
  | 246 => read (r64 s .x4) 1512 8
  | 251 => write (r64 s .x4) 1512
  | 253 => write (r64 s .x4) 1496
  | 255 => s.spAligned = true ∧ read s.sp 16 8
  | 256 => s.spAligned = true ∧ read s.sp 56 8
  | 257 => s.spAligned = true ∧ read s.sp 24 8
  | 258 => s.spAligned = true ∧ read s.sp 32 8
  | 261 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 8 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 9 => load .x7 (r64 s .x4) 1432
  | 10 => write .x5 (r64 s .x7)
  | 11 => write .x5 ((r64 s .x5) &&& 255)
  | 12 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 13 => if !s.pstate.z then s.setPC (base+1020) else s.setPC next
  | 14 => write .x5 (r64 s .x7)
  | 15 => write .x5 ((r64 s .x5) >>> 8)
  | 16 => write .x5 ((r64 s .x5) &&& 255)
  | 17 => store s.sp 104 .x5
  | 18 => write .x5 (r64 s .x7)
  | 19 => write .x5 ((r64 s .x5) >>> 16)
  | 20 => write .x5 ((r64 s .x5) &&& 255)
  | 21 => write .x5 ((r64 s .x5) <<< 8)
  | 22 => write .x6 (r64 s .x7)
  | 23 => write .x6 ((r64 s .x6) >>> 24)
  | 24 => write .x6 ((r64 s .x6) &&& 255)
  | 25 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 26 => store s.sp 112 .x5
  | 27 => write .x5 (r64 s .x7)
  | 28 => write .x5 ((r64 s .x5) >>> 32)
  | 29 => write .x5 ((r64 s .x5) &&& 255)
  | 30 => write .x5 ((r64 s .x5) <<< 8)
  | 31 => write .x6 (r64 s .x7)
  | 32 => write .x6 ((r64 s .x6) >>> 40)
  | 33 => write .x6 ((r64 s .x6) &&& 255)
  | 34 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 35 => write .x5 ((r64 s .x5) <<< 8)
  | 36 => write .x6 (r64 s .x7)
  | 37 => write .x6 ((r64 s .x6) >>> 48)
  | 38 => write .x6 ((r64 s .x6) &&& 255)
  | 39 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 40 => write .x5 ((r64 s .x5) <<< 8)
  | 41 => write .x6 (r64 s .x7)
  | 42 => write .x6 ((r64 s .x6) >>> 56)
  | 43 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 44 => store s.sp 72 .x5
  | 45 => load .x7 (r64 s .x4) 1440
  | 46 => write .x5 (r64 s .x7)
  | 47 => write .x5 ((r64 s .x5) &&& 255)
  | 48 => write .x5 ((r64 s .x5) <<< 8)
  | 49 => write .x6 (r64 s .x7)
  | 50 => write .x6 ((r64 s .x6) >>> 8)
  | 51 => write .x6 ((r64 s .x6) &&& 255)
  | 52 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 53 => write .x5 ((r64 s .x5) <<< 8)
  | 54 => write .x6 (r64 s .x7)
  | 55 => write .x6 ((r64 s .x6) >>> 16)
  | 56 => write .x6 ((r64 s .x6) &&& 255)
  | 57 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 58 => write .x5 ((r64 s .x5) <<< 8)
  | 59 => write .x6 (r64 s .x7)
  | 60 => write .x6 ((r64 s .x6) >>> 24)
  | 61 => write .x6 ((r64 s .x6) &&& 255)
  | 62 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 63 => store s.sp 40 .x5
  | 64 => load .x6 s.sp 104
  | 65 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 66 => if s.pstate.z then s.setPC (base+856) else s.setPC next
  | 67 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 68 => if s.pstate.c then s.setPC (base+1020) else s.setPC next
  | 69 => load .x5 s.sp 72
  | 70 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 71 => if s.pstate.z then s.setPC (base+1020) else s.setPC next
  | 72 => load .x6 s.sp 48
  | 73 => store s.sp 64 .x6
  | 74 => load .x5 s.sp 112
  | 75 => write .x5 ((r64 s .x5) &&& 1)
  | 76 => write .x6 1
  | 77 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 78 => store s.sp 80 .x6
  | 79 => write .x1 (s.sp + 64)
  | 80 => write .x2 (s.sp + 88)
  | 81 => (s.writeReg64 .lr next).setPC (base-77184)
  | 82 => load .x5 s.sp 88
  | 83 => (s.setPState (AddWithCarry64 (r64 s .x5) 1 false).2).setPC next
  | 84 => if s.pstate.z then s.setPC (base+1020) else s.setPC next
  | 85 => load .x0 s.sp 16
  | 86 => load .x4 s.sp 48
  | 87 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 88 => load .x6 s.sp 112
  | 89 => store (r64 s .x4) 1480 .x6
  | 90 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 91 => if s.pstate.z then s.setPC (base+824) else s.setPC next
  | 92 => write .x1 (s.sp + 88)
  | 93 => write .x2 (s.sp + 96)
  | 94 => (s.writeReg64 .lr next).setPC (base-85424)
  | 95 => load .x0 s.sp 16
  | 96 => load .x4 s.sp 48
  | 97 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 98 => load .x3 s.sp 96
  | 99 => store (r64 s .x4) 1464 .x3
  | 100 => load .x5 s.sp 88
  | 101 => write .x5 ((r64 s .x5) + (r64 s .x0))
  | 102 => load .x6 s.sp 40
  | 103 => load .x7 s.sp 104
  | 104 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next
  | 105 => if !s.pstate.z then s.setPC (base+456) else s.setPC next
  | 106 => load .x7 (r64 s .x5) 72
  | 107 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x6))).setPC next
  | 108 => if s.pstate.c then s.setPC (base+440) else s.setPC next
  | 109 => s.setPC (base+1020)
  | 110 => store (r64 s .x4) 1472 .x6
  | 111 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 112 => if !s.pstate.z then s.setPC (base+1040) else s.setPC next
  | 113 => s.setPC (base+468)
  | 114 => load .x7 (r64 s .x5) 64
  | 115 => write .x7 ((r64 s .x7) + (r64 s .x6))
  | 116 => store (r64 s .x5) 64 .x7
  | 117 => load .x5 s.sp 88
  | 118 => store s.sp 64 .x5
  | 119 => write .x5 ((r64 s .x5) + (r64 s .x0))
  | 120 => load .x6 s.sp 48
  | 121 => store s.sp 240 .x6
  | 122 => write .x6 1
  | 123 => store s.sp 248 .x6
  | 124 => load .x6 (r64 s .x5) 0
  | 125 => write .x6 ((r64 s .x6) <<< 32)
  | 126 => write .x6 ((r64 s .x6) ||| (r64 s .x3))
  | 127 => store s.sp 224 .x6
  | 128 => write .x6 7
  | 129 => store s.sp 232 .x6
  | 130 => load .x6 (r64 s .x4) 1480
  | 131 => write .x6 ((r64 s .x6) &&& 8)
  | 132 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 133 => if s.pstate.z then s.setPC (base+808) else s.setPC next
  | 134 => store s.sp 88 .x3
  | 135 => write .x3 (r64 s .x5)
  | 136 => load .x6 (r64 s .x3) 312
  | 137 => store s.sp 72 .x6
  | 138 => load .x6 (r64 s .x3) 288
  | 139 => store s.sp 80 .x6
  | 140 => load .x6 s.sp 48
  | 141 => store s.sp 96 .x6
  | 142 => write .x6 ((r64 s .x6) + 1520)
  | 143 => store s.sp 104 .x6
  | 144 => load .x6 (r64 s .x4) 1528
  | 145 => store s.sp 176 .x6
  | 146 => load .x6 (r64 s .x4) 1544
  | 147 => store s.sp 184 .x6
  | 148 => load .x6 (r64 s .x3) 24
  | 149 => store s.sp 128 .x6
  | 150 => load .x6 (r64 s .x3) 96
  | 151 => store s.sp 136 .x6
  | 152 => load .x6 (r64 s .x3) 104
  | 153 => store s.sp 144 .x6
  | 154 => load .x6 (r64 s .x3) 0
  | 155 => write .x6 ((r64 s .x6) <<< 32)
  | 156 => write .x6 ((r64 s .x6) >>> 32)
  | 157 => store s.sp 152 .x6
  | 158 => write .x6 18446744073709551615
  | 159 => store s.sp 192 .x6
  | 160 => load .x7 (r64 s .x3) 120
  | 161 => store s.sp 168 .x7
  | 162 => load .x5 (r64 s .x0) 1312
  | 163 => (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next
  | 164 => if s.pstate.z then s.setPC (base+680) else s.setPC next
  | 165 => write .x6 368
  | 166 => write .x7 ((r64 s .x7) * (r64 s .x6))
  | 167 => write .x7 ((r64 s .x7) + (r64 s .x5))
  | 168 => write .x7 ((r64 s .x7) + 112)
  | 169 => store s.sp 104 .x7
  | 170 => load .x7 (r64 s .x3) 112
  | 171 => store s.sp 160 .x7
  | 172 => write .x6 0
  | 173 => store s.sp 112 .x6
  | 174 => (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next
  | 175 => if s.pstate.z then s.setPC (base+724) else s.setPC next
  | 176 => write .x6 368
  | 177 => write .x7 ((r64 s .x7) * (r64 s .x6))
  | 178 => write .x7 ((r64 s .x7) + (r64 s .x5))
  | 179 => write .x7 ((r64 s .x7) + 120)
  | 180 => store s.sp 112 .x7
  | 181 => write .x6 0
  | 182 => store s.sp 120 .x6
  | 183 => load .x6 (r64 s .x3) 32
  | 184 => write .x6 ((r64 s .x6) - 1)
  | 185 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 186 => if s.pstate.c then s.setPC (base+808) else s.setPC next
  | 187 => load .x6 (r64 s .x3) 56
  | 188 => (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next
  | 189 => if s.pstate.z then s.setPC (base+808) else s.setPC next
  | 190 => write .x7 184
  | 191 => write .x6 ((r64 s .x6) * (r64 s .x7))
  | 192 => load .x7 (r64 s .x0) 1328
  | 193 => write .x6 ((r64 s .x6) + (r64 s .x7))
  | 194 => store s.sp 120 .x6
  | 195 => write .x6 ((r64 s .x6) + (r64 s .x0))
  | 196 => load .x7 (r64 s .x6) 80
  | 197 => store s.sp 200 .x7
  | 198 => load .x7 (r64 s .x6) 88
  | 199 => store s.sp 208 .x7
  | 200 => load .x7 (r64 s .x6) 72
  | 201 => store s.sp 216 .x7
  | 202 => write .x1 (s.sp + 64)
  | 203 => load .x2 s.sp 24
  | 204 => (s.writeReg64 .lr next).setPC (base-9632)
  | 205 => s.setPC (base+1040)
  | 206 => write .x5 18446744073709551615
  | 207 => store (r64 s .x4) 1464 .x5
  | 208 => load .x6 s.sp 104
  | 209 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 210 => if !s.pstate.z then s.setPC (base+1040) else s.setPC next
  | 211 => load .x6 s.sp 40
  | 212 => store (r64 s .x4) 1472 .x6
  | 213 => s.setPC (base+1040)
  | 214 => load .x6 s.sp 112
  | 215 => write .x6 ((r64 s .x6) &&& 1)
  | 216 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 217 => if s.pstate.z then s.setPC (base+1040) else s.setPC next
  | 218 => load .x6 (r64 s .x4) 1496
  | 219 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 4)).setPC next
  | 220 => if s.pstate.c then s.setPC (base+1040) else s.setPC next
  | 221 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 222 => if s.pstate.c then s.setPC (base+952) else s.setPC next
  | 223 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 224 => if !s.pstate.z then s.setPC (base+924) else s.setPC next
  | 225 => load .x7 (r64 s .x4) 1504
  | 226 => write .x7 ((r64 s .x7) >>> 32)
  | 227 => write .x7 ((r64 s .x7) <<< 32)
  | 228 => write .x7 ((r64 s .x7) ||| (r64 s .x5))
  | 229 => store (r64 s .x4) 1504 .x7
  | 230 => s.setPC (base+1008)
  | 231 => load .x7 (r64 s .x4) 1504
  | 232 => write .x7 ((r64 s .x7) <<< 32)
  | 233 => write .x7 ((r64 s .x7) >>> 32)
  | 234 => write .x5 ((r64 s .x5) <<< 32)
  | 235 => write .x7 ((r64 s .x7) ||| (r64 s .x5))
  | 236 => store (r64 s .x4) 1504 .x7
  | 237 => s.setPC (base+1008)
  | 238 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 239 => if !s.pstate.z then s.setPC (base+984) else s.setPC next
  | 240 => load .x7 (r64 s .x4) 1512
  | 241 => write .x7 ((r64 s .x7) >>> 32)
  | 242 => write .x7 ((r64 s .x7) <<< 32)
  | 243 => write .x7 ((r64 s .x7) ||| (r64 s .x5))
  | 244 => store (r64 s .x4) 1512 .x7
  | 245 => s.setPC (base+1008)
  | 246 => load .x7 (r64 s .x4) 1512
  | 247 => write .x7 ((r64 s .x7) <<< 32)
  | 248 => write .x7 ((r64 s .x7) >>> 32)
  | 249 => write .x5 ((r64 s .x5) <<< 32)
  | 250 => write .x7 ((r64 s .x7) ||| (r64 s .x5))
  | 251 => store (r64 s .x4) 1512 .x7
  | 252 => write .x6 ((r64 s .x6) + 1)
  | 253 => store (r64 s .x4) 1496 .x6
  | 254 => s.setPC (base+1040)
  | 255 => load .x0 s.sp 16
  | 256 => load .x1 s.sp 56
  | 257 => load .x2 s.sp 24
  | 258 => load .x3 s.sp 32
  | 259 => (s.writeReg64 .lr next).setPC (base-78048)
  | 260 => write .x0 0
  | 261 =>
    let restored := (s.writeReg64 .sp (address s.sp 256)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 262 => s.setPC (r64 s .lr)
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
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base 40
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x4) 1432) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base 44
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x7)) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base 48
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 255)) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base 52
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base 56
    if !s.pstate.z then s.setPC (base+1020) else s.setPC next) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base 60
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x7)) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base 64
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 8)) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base 68
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 255)) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base 72
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x5) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base 76
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x7)) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base 80
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 16)) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base 84
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 255)) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base 88
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 8)) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base 92
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x7)) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base 96
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 24)) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base 100
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 255)) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base 104
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x5) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x7)) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 32)) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 255)) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 8)) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x7)) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 40)) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 255)) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 8)) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x7)) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base 152
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 48)) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base 156
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 255)) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base 160
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base 164
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 8)) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base 168
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x7)) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base 172
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 56)) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base 176
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base 180
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x5) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base 184
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x4) 1440) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base 188
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x7)) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base 192
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 255)) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base 196
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 8)) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base 200
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x7)) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base 204
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 8)) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base 208
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 255)) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base 212
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base 216
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 8)) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base 220
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x7)) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base 224
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 16)) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base 228
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 255)) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base 232
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base 236
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 8)) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base 240
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x7)) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base 244
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 24)) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base 248
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 255)) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base 252
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base 256
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 40 .x5) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base 260
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 104) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base 264
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base 268
    if s.pstate.z then s.setPC (base+856) else s.setPC next) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base 272
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base 276
    if s.pstate.c then s.setPC (base+1020) else s.setPC next) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base 280
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 72) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base 284
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base 288
    if s.pstate.z then s.setPC (base+1020) else s.setPC next) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base 292
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base 296
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x6) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base 300
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 112) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base 304
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 1)) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base 308
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 1) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base 312
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base 316
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x6) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base 320
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base 324
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 88)) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base 328
    (s.writeReg64 .lr next).setPC (base-77184)) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base 332
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 88) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base 336
    (s.setPState (AddWithCarry64 (r64 s .x5) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base 340
    if s.pstate.z then s.setPC (base+1020) else s.setPC next) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base 344
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base 348
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base 352
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base 356
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 112) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base 360
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1480 .x6) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base 364
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base 368
    if s.pstate.z then s.setPC (base+824) else s.setPC next) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base 372
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 88)) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base 376
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 96)) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base 380
    (s.writeReg64 .lr next).setPC (base-85424)) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base 384
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base 388
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base 392
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base 396
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 96) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base 400
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1464 .x3) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base 404
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 88) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base 408
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base 412
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 40) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base 416
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 104) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base 420
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base 424
    if !s.pstate.z then s.setPC (base+456) else s.setPC next) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base 428
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x5) 72) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base 432
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x6))).setPC next) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base 436
    if s.pstate.c then s.setPC (base+440) else s.setPC next) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    s.setPC (base+1020)) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base 444
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1472 .x6) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base 448
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base 452
    if !s.pstate.z then s.setPC (base+1040) else s.setPC next) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    s.setPC (base+468)) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base 460
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x5) 64) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base 464
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base 468
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x5) 64 .x7) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base 472
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 88) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base 476
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base 480
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base 484
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base 488
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 240 .x6) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base 492
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 1) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base 496
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 248 .x6) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base 500
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x5) 0) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base 504
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base 508
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) ||| (r64 s .x3))) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base 512
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 224 .x6) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base 516
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 7) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base 520
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 232 .x6) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base 524
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1480) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base 528
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 8)) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base 532
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base 536
    if s.pstate.z then s.setPC (base+808) else s.setPC next) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base 540
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 88 .x3) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base 544
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (r64 s .x5)) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base 548
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 312) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base 552
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x6) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base 556
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 288) := rfl

@[simp] theorem scalarAt139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base 560
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x6) := rfl

@[simp] theorem scalarAt140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base 564
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt141 (base : Word) (s : State) : scalar base s 141 = (
    let next := address base 568
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x6) := rfl

@[simp] theorem scalarAt142 (base : Word) (s : State) : scalar base s 142 = (
    let next := address base 572
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + 1520)) := rfl

@[simp] theorem scalarAt143 (base : Word) (s : State) : scalar base s 143 = (
    let next := address base 576
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x6) := rfl

@[simp] theorem scalarAt144 (base : Word) (s : State) : scalar base s 144 = (
    let next := address base 580
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1528) := rfl

@[simp] theorem scalarAt145 (base : Word) (s : State) : scalar base s 145 = (
    let next := address base 584
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 176 .x6) := rfl

@[simp] theorem scalarAt146 (base : Word) (s : State) : scalar base s 146 = (
    let next := address base 588
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1544) := rfl

@[simp] theorem scalarAt147 (base : Word) (s : State) : scalar base s 147 = (
    let next := address base 592
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 184 .x6) := rfl

@[simp] theorem scalarAt148 (base : Word) (s : State) : scalar base s 148 = (
    let next := address base 596
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 24) := rfl

@[simp] theorem scalarAt149 (base : Word) (s : State) : scalar base s 149 = (
    let next := address base 600
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x6) := rfl

@[simp] theorem scalarAt150 (base : Word) (s : State) : scalar base s 150 = (
    let next := address base 604
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 96) := rfl

@[simp] theorem scalarAt151 (base : Word) (s : State) : scalar base s 151 = (
    let next := address base 608
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 136 .x6) := rfl

@[simp] theorem scalarAt152 (base : Word) (s : State) : scalar base s 152 = (
    let next := address base 612
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 104) := rfl

@[simp] theorem scalarAt153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base 616
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x6) := rfl

@[simp] theorem scalarAt154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base 620
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 0) := rfl

@[simp] theorem scalarAt155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base 624
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base 628
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 32)) := rfl

@[simp] theorem scalarAt157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base 632
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 152 .x6) := rfl

@[simp] theorem scalarAt158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base 636
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 18446744073709551615) := rfl

@[simp] theorem scalarAt159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base 640
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 192 .x6) := rfl

@[simp] theorem scalarAt160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base 644
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x3) 120) := rfl

@[simp] theorem scalarAt161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base 648
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 168 .x7) := rfl

@[simp] theorem scalarAt162 (base : Word) (s : State) : scalar base s 162 = (
    let next := address base 652
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1312) := rfl

@[simp] theorem scalarAt163 (base : Word) (s : State) : scalar base s 163 = (
    let next := address base 656
    (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt164 (base : Word) (s : State) : scalar base s 164 = (
    let next := address base 660
    if s.pstate.z then s.setPC (base+680) else s.setPC next) := rfl

@[simp] theorem scalarAt165 (base : Word) (s : State) : scalar base s 165 = (
    let next := address base 664
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 368) := rfl

@[simp] theorem scalarAt166 (base : Word) (s : State) : scalar base s 166 = (
    let next := address base 668
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt167 (base : Word) (s : State) : scalar base s 167 = (
    let next := address base 672
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt168 (base : Word) (s : State) : scalar base s 168 = (
    let next := address base 676
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 112)) := rfl

@[simp] theorem scalarAt169 (base : Word) (s : State) : scalar base s 169 = (
    let next := address base 680
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x7) := rfl

@[simp] theorem scalarAt170 (base : Word) (s : State) : scalar base s 170 = (
    let next := address base 684
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x3) 112) := rfl

@[simp] theorem scalarAt171 (base : Word) (s : State) : scalar base s 171 = (
    let next := address base 688
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 160 .x7) := rfl

@[simp] theorem scalarAt172 (base : Word) (s : State) : scalar base s 172 = (
    let next := address base 692
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt173 (base : Word) (s : State) : scalar base s 173 = (
    let next := address base 696
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x6) := rfl

@[simp] theorem scalarAt174 (base : Word) (s : State) : scalar base s 174 = (
    let next := address base 700
    (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt175 (base : Word) (s : State) : scalar base s 175 = (
    let next := address base 704
    if s.pstate.z then s.setPC (base+724) else s.setPC next) := rfl

@[simp] theorem scalarAt176 (base : Word) (s : State) : scalar base s 176 = (
    let next := address base 708
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 368) := rfl

@[simp] theorem scalarAt177 (base : Word) (s : State) : scalar base s 177 = (
    let next := address base 712
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt178 (base : Word) (s : State) : scalar base s 178 = (
    let next := address base 716
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt179 (base : Word) (s : State) : scalar base s 179 = (
    let next := address base 720
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 120)) := rfl

@[simp] theorem scalarAt180 (base : Word) (s : State) : scalar base s 180 = (
    let next := address base 724
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x7) := rfl

@[simp] theorem scalarAt181 (base : Word) (s : State) : scalar base s 181 = (
    let next := address base 728
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt182 (base : Word) (s : State) : scalar base s 182 = (
    let next := address base 732
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt183 (base : Word) (s : State) : scalar base s 183 = (
    let next := address base 736
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 32) := rfl

@[simp] theorem scalarAt184 (base : Word) (s : State) : scalar base s 184 = (
    let next := address base 740
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt185 (base : Word) (s : State) : scalar base s 185 = (
    let next := address base 744
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt186 (base : Word) (s : State) : scalar base s 186 = (
    let next := address base 748
    if s.pstate.c then s.setPC (base+808) else s.setPC next) := rfl

@[simp] theorem scalarAt187 (base : Word) (s : State) : scalar base s 187 = (
    let next := address base 752
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 56) := rfl

@[simp] theorem scalarAt188 (base : Word) (s : State) : scalar base s 188 = (
    let next := address base 756
    (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt189 (base : Word) (s : State) : scalar base s 189 = (
    let next := address base 760
    if s.pstate.z then s.setPC (base+808) else s.setPC next) := rfl

@[simp] theorem scalarAt190 (base : Word) (s : State) : scalar base s 190 = (
    let next := address base 764
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 184) := rfl

@[simp] theorem scalarAt191 (base : Word) (s : State) : scalar base s 191 = (
    let next := address base 768
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt192 (base : Word) (s : State) : scalar base s 192 = (
    let next := address base 772
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x0) 1328) := rfl

@[simp] theorem scalarAt193 (base : Word) (s : State) : scalar base s 193 = (
    let next := address base 776
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt194 (base : Word) (s : State) : scalar base s 194 = (
    let next := address base 780
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt195 (base : Word) (s : State) : scalar base s 195 = (
    let next := address base 784
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt196 (base : Word) (s : State) : scalar base s 196 = (
    let next := address base 788
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 80) := rfl

@[simp] theorem scalarAt197 (base : Word) (s : State) : scalar base s 197 = (
    let next := address base 792
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 200 .x7) := rfl

@[simp] theorem scalarAt198 (base : Word) (s : State) : scalar base s 198 = (
    let next := address base 796
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 88) := rfl

@[simp] theorem scalarAt199 (base : Word) (s : State) : scalar base s 199 = (
    let next := address base 800
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 208 .x7) := rfl

@[simp] theorem scalarAt200 (base : Word) (s : State) : scalar base s 200 = (
    let next := address base 804
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 72) := rfl

@[simp] theorem scalarAt201 (base : Word) (s : State) : scalar base s 201 = (
    let next := address base 808
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 216 .x7) := rfl

@[simp] theorem scalarAt202 (base : Word) (s : State) : scalar base s 202 = (
    let next := address base 812
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt203 (base : Word) (s : State) : scalar base s 203 = (
    let next := address base 816
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x2 s.sp 24) := rfl

@[simp] theorem scalarAt204 (base : Word) (s : State) : scalar base s 204 = (
    let next := address base 820
    (s.writeReg64 .lr next).setPC (base-9632)) := rfl

@[simp] theorem scalarAt205 (base : Word) (s : State) : scalar base s 205 = (
    s.setPC (base+1040)) := rfl

@[simp] theorem scalarAt206 (base : Word) (s : State) : scalar base s 206 = (
    let next := address base 828
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 18446744073709551615) := rfl

@[simp] theorem scalarAt207 (base : Word) (s : State) : scalar base s 207 = (
    let next := address base 832
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1464 .x5) := rfl

@[simp] theorem scalarAt208 (base : Word) (s : State) : scalar base s 208 = (
    let next := address base 836
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 104) := rfl

@[simp] theorem scalarAt209 (base : Word) (s : State) : scalar base s 209 = (
    let next := address base 840
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt210 (base : Word) (s : State) : scalar base s 210 = (
    let next := address base 844
    if !s.pstate.z then s.setPC (base+1040) else s.setPC next) := rfl

@[simp] theorem scalarAt211 (base : Word) (s : State) : scalar base s 211 = (
    let next := address base 848
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 40) := rfl

@[simp] theorem scalarAt212 (base : Word) (s : State) : scalar base s 212 = (
    let next := address base 852
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1472 .x6) := rfl

@[simp] theorem scalarAt213 (base : Word) (s : State) : scalar base s 213 = (
    s.setPC (base+1040)) := rfl

@[simp] theorem scalarAt214 (base : Word) (s : State) : scalar base s 214 = (
    let next := address base 860
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 112) := rfl

@[simp] theorem scalarAt215 (base : Word) (s : State) : scalar base s 215 = (
    let next := address base 864
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 1)) := rfl

@[simp] theorem scalarAt216 (base : Word) (s : State) : scalar base s 216 = (
    let next := address base 868
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt217 (base : Word) (s : State) : scalar base s 217 = (
    let next := address base 872
    if s.pstate.z then s.setPC (base+1040) else s.setPC next) := rfl

@[simp] theorem scalarAt218 (base : Word) (s : State) : scalar base s 218 = (
    let next := address base 876
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1496) := rfl

@[simp] theorem scalarAt219 (base : Word) (s : State) : scalar base s 219 = (
    let next := address base 880
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 4)).setPC next) := rfl

@[simp] theorem scalarAt220 (base : Word) (s : State) : scalar base s 220 = (
    let next := address base 884
    if s.pstate.c then s.setPC (base+1040) else s.setPC next) := rfl

@[simp] theorem scalarAt221 (base : Word) (s : State) : scalar base s 221 = (
    let next := address base 888
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt222 (base : Word) (s : State) : scalar base s 222 = (
    let next := address base 892
    if s.pstate.c then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt223 (base : Word) (s : State) : scalar base s 223 = (
    let next := address base 896
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt224 (base : Word) (s : State) : scalar base s 224 = (
    let next := address base 900
    if !s.pstate.z then s.setPC (base+924) else s.setPC next) := rfl

@[simp] theorem scalarAt225 (base : Word) (s : State) : scalar base s 225 = (
    let next := address base 904
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x4) 1504) := rfl

@[simp] theorem scalarAt226 (base : Word) (s : State) : scalar base s 226 = (
    let next := address base 908
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) >>> 32)) := rfl

@[simp] theorem scalarAt227 (base : Word) (s : State) : scalar base s 227 = (
    let next := address base 912
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) <<< 32)) := rfl

@[simp] theorem scalarAt228 (base : Word) (s : State) : scalar base s 228 = (
    let next := address base 916
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt229 (base : Word) (s : State) : scalar base s 229 = (
    let next := address base 920
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1504 .x7) := rfl

@[simp] theorem scalarAt230 (base : Word) (s : State) : scalar base s 230 = (
    s.setPC (base+1008)) := rfl

@[simp] theorem scalarAt231 (base : Word) (s : State) : scalar base s 231 = (
    let next := address base 928
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x4) 1504) := rfl

@[simp] theorem scalarAt232 (base : Word) (s : State) : scalar base s 232 = (
    let next := address base 932
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) <<< 32)) := rfl

@[simp] theorem scalarAt233 (base : Word) (s : State) : scalar base s 233 = (
    let next := address base 936
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) >>> 32)) := rfl

@[simp] theorem scalarAt234 (base : Word) (s : State) : scalar base s 234 = (
    let next := address base 940
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 32)) := rfl

@[simp] theorem scalarAt235 (base : Word) (s : State) : scalar base s 235 = (
    let next := address base 944
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt236 (base : Word) (s : State) : scalar base s 236 = (
    let next := address base 948
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1504 .x7) := rfl

@[simp] theorem scalarAt237 (base : Word) (s : State) : scalar base s 237 = (
    s.setPC (base+1008)) := rfl

@[simp] theorem scalarAt238 (base : Word) (s : State) : scalar base s 238 = (
    let next := address base 956
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt239 (base : Word) (s : State) : scalar base s 239 = (
    let next := address base 960
    if !s.pstate.z then s.setPC (base+984) else s.setPC next) := rfl

@[simp] theorem scalarAt240 (base : Word) (s : State) : scalar base s 240 = (
    let next := address base 964
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x4) 1512) := rfl

@[simp] theorem scalarAt241 (base : Word) (s : State) : scalar base s 241 = (
    let next := address base 968
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) >>> 32)) := rfl

@[simp] theorem scalarAt242 (base : Word) (s : State) : scalar base s 242 = (
    let next := address base 972
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) <<< 32)) := rfl

@[simp] theorem scalarAt243 (base : Word) (s : State) : scalar base s 243 = (
    let next := address base 976
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt244 (base : Word) (s : State) : scalar base s 244 = (
    let next := address base 980
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1512 .x7) := rfl

@[simp] theorem scalarAt245 (base : Word) (s : State) : scalar base s 245 = (
    s.setPC (base+1008)) := rfl

@[simp] theorem scalarAt246 (base : Word) (s : State) : scalar base s 246 = (
    let next := address base 988
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x4) 1512) := rfl

@[simp] theorem scalarAt247 (base : Word) (s : State) : scalar base s 247 = (
    let next := address base 992
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) <<< 32)) := rfl

@[simp] theorem scalarAt248 (base : Word) (s : State) : scalar base s 248 = (
    let next := address base 996
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) >>> 32)) := rfl

@[simp] theorem scalarAt249 (base : Word) (s : State) : scalar base s 249 = (
    let next := address base 1000
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 32)) := rfl

@[simp] theorem scalarAt250 (base : Word) (s : State) : scalar base s 250 = (
    let next := address base 1004
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt251 (base : Word) (s : State) : scalar base s 251 = (
    let next := address base 1008
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1512 .x7) := rfl

@[simp] theorem scalarAt252 (base : Word) (s : State) : scalar base s 252 = (
    let next := address base 1012
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + 1)) := rfl

@[simp] theorem scalarAt253 (base : Word) (s : State) : scalar base s 253 = (
    let next := address base 1016
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1496 .x6) := rfl

@[simp] theorem scalarAt254 (base : Word) (s : State) : scalar base s 254 = (
    s.setPC (base+1040)) := rfl

@[simp] theorem scalarAt255 (base : Word) (s : State) : scalar base s 255 = (
    let next := address base 1024
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt256 (base : Word) (s : State) : scalar base s 256 = (
    let next := address base 1028
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 56) := rfl

@[simp] theorem scalarAt257 (base : Word) (s : State) : scalar base s 257 = (
    let next := address base 1032
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x2 s.sp 24) := rfl

@[simp] theorem scalarAt258 (base : Word) (s : State) : scalar base s 258 = (
    let next := address base 1036
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 32) := rfl

@[simp] theorem scalarAt259 (base : Word) (s : State) : scalar base s 259 = (
    let next := address base 1040
    (s.writeReg64 .lr next).setPC (base-78048)) := rfl

@[simp] theorem scalarAt260 (base : Word) (s : State) : scalar base s 260 = (
    let next := address base 1044
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt261 (base : Word) (s : State) : scalar base s 261 = (
    let next := address base 1048
    let restored := (s.writeReg64 .sp (address s.sp 256)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt262 (base : Word) (s : State) : scalar base s 262 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_yamux_frame_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138, scalarAt139, scalarAt140, scalarAt141, scalarAt142, scalarAt143, scalarAt144, scalarAt145, scalarAt146, scalarAt147, scalarAt148, scalarAt149, scalarAt150, scalarAt151, scalarAt152, scalarAt153, scalarAt154, scalarAt155, scalarAt156, scalarAt157, scalarAt158, scalarAt159, scalarAt160, scalarAt161, scalarAt162, scalarAt163, scalarAt164, scalarAt165, scalarAt166, scalarAt167, scalarAt168, scalarAt169, scalarAt170, scalarAt171, scalarAt172, scalarAt173, scalarAt174, scalarAt175, scalarAt176, scalarAt177, scalarAt178, scalarAt179, scalarAt180, scalarAt181, scalarAt182, scalarAt183, scalarAt184, scalarAt185, scalarAt186, scalarAt187, scalarAt188, scalarAt189, scalarAt190, scalarAt191, scalarAt192, scalarAt193, scalarAt194, scalarAt195, scalarAt196, scalarAt197, scalarAt198, scalarAt199, scalarAt200, scalarAt201, scalarAt202, scalarAt203, scalarAt204, scalarAt205, scalarAt206, scalarAt207, scalarAt208, scalarAt209, scalarAt210, scalarAt211, scalarAt212, scalarAt213, scalarAt214, scalarAt215, scalarAt216, scalarAt217, scalarAt218, scalarAt219, scalarAt220, scalarAt221, scalarAt222, scalarAt223, scalarAt224, scalarAt225, scalarAt226, scalarAt227, scalarAt228, scalarAt229, scalarAt230, scalarAt231, scalarAt232, scalarAt233, scalarAt234, scalarAt235, scalarAt236, scalarAt237, scalarAt238, scalarAt239, scalarAt240, scalarAt241, scalarAt242, scalarAt243, scalarAt244, scalarAt245, scalarAt246, scalarAt247, scalarAt248, scalarAt249, scalarAt250, scalarAt251, scalarAt252, scalarAt253, scalarAt254, scalarAt255, scalarAt256, scalarAt257, scalarAt258, scalarAt259, scalarAt260, scalarAt261, scalarAt262]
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


end Libp2p.YamuxFrame.ARM64
