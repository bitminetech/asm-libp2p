import Models.ConnTeardownARM64
import Proofs.ShellSizeARM64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 240) 0 ∧ write (s.sp - 240) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16
  | 3 => s.spAligned = true ∧ write s.sp 24
  | 4 => read (r64 s .x3) 0 8
  | 5 => s.spAligned = true ∧ write s.sp 32
  | 6 => read (r64 s .x1) 0 8
  | 7 => s.spAligned = true ∧ write s.sp 40
  | 8 => read (r64 s .x1) 8 8
  | 9 => s.spAligned = true ∧ write s.sp 48
  | 10 => s.spAligned = true ∧ read s.sp 16 8
  | 11 => s.spAligned = true ∧ read s.sp 48 8
  | 13 => read (r64 s .x4) 1520 8
  | 16 => s.spAligned = true ∧ write s.sp 88
  | 17 => read (r64 s .x0) 1312 8
  | 21 => s.spAligned = true ∧ write s.sp 64
  | 23 => read (r64 s .x3) 312 8
  | 24 => s.spAligned = true ∧ write s.sp 72
  | 25 => read (r64 s .x3) 288 8
  | 26 => s.spAligned = true ∧ write s.sp 80
  | 27 => s.spAligned = true ∧ read s.sp 48 8
  | 28 => s.spAligned = true ∧ write s.sp 96
  | 30 => s.spAligned = true ∧ write s.sp 104
  | 31 => read (r64 s .x4) 1528 8
  | 32 => s.spAligned = true ∧ write s.sp 176
  | 33 => read (r64 s .x4) 1544 8
  | 34 => s.spAligned = true ∧ write s.sp 184
  | 35 => read (r64 s .x4) 1464 8
  | 36 => s.spAligned = true ∧ write s.sp 192
  | 37 => read (r64 s .x3) 24 8
  | 38 => s.spAligned = true ∧ write s.sp 128
  | 39 => read (r64 s .x3) 96 8
  | 40 => s.spAligned = true ∧ write s.sp 136
  | 41 => read (r64 s .x3) 104 8
  | 42 => s.spAligned = true ∧ write s.sp 144
  | 43 => read (r64 s .x3) 0 8
  | 45 => s.spAligned = true ∧ read s.sp 88 8
  | 47 => s.spAligned = true ∧ write s.sp 224
  | 49 => s.spAligned = true ∧ write s.sp 152
  | 51 => s.spAligned = true ∧ write s.sp 232
  | 53 => s.spAligned = true ∧ write s.sp 168
  | 54 => read (r64 s .x3) 112 8
  | 55 => s.spAligned = true ∧ write s.sp 160
  | 57 => s.spAligned = true ∧ write s.sp 112
  | 64 => s.spAligned = true ∧ write s.sp 112
  | 66 => s.spAligned = true ∧ write s.sp 120
  | 67 => read (r64 s .x3) 32 8
  | 71 => read (r64 s .x3) 56 8
  | 76 => read (r64 s .x0) 1328 8
  | 78 => s.spAligned = true ∧ write s.sp 120
  | 80 => read (r64 s .x6) 80 8
  | 81 => s.spAligned = true ∧ write s.sp 200
  | 82 => read (r64 s .x6) 88 8
  | 83 => s.spAligned = true ∧ write s.sp 208
  | 84 => read (r64 s .x6) 72 8
  | 85 => s.spAligned = true ∧ write s.sp 216
  | 86 => s.spAligned = true
  | 87 => s.spAligned = true ∧ read s.sp 24 8
  | 90 => read (r64 s .x4) 16 8
  | 94 => write (r64 s .x4) 16
  | 95 => s.spAligned = true ∧ write s.sp 64
  | 96 => s.spAligned = true ∧ read s.sp 48 8
  | 97 => s.spAligned = true ∧ write s.sp 72
  | 100 => read (r64 s .x0) 1328 8
  | 103 => s.spAligned = true ∧ write s.sp 56
  | 104 => read (r64 s .x3) 8 8
  | 107 => read (r64 s .x0) 1296 8
  | 111 => s.spAligned = true
  | 112 => s.spAligned = true
  | 114 => s.spAligned = true ∧ read s.sp 80 8
  | 117 => s.spAligned = true ∧ read s.sp 16 8
  | 118 => s.spAligned = true ∧ read s.sp 56 8
  | 119 => read (r64 s .x0) 1296 8
  | 128 => write (r64 s .x4) 8
  | 130 => read (r64 s .x3) 8 8
  | 132 => read (r64 s .x4) 72 8
  | 135 => write (r64 s .x4) 72
  | 136 => read (r64 s .x3) 48 8
  | 137 => write (r64 s .x4) 96
  | 138 => read (r64 s .x3) 56 8
  | 139 => write (r64 s .x4) 104
  | 140 => read (r64 s .x3) 32 8
  | 141 => write (r64 s .x4) 112
  | 142 => s.spAligned = true
  | 145 => s.spAligned = true ∧ read s.sp 16 8
  | 146 => s.spAligned = true ∧ read s.sp 32 8
  | 147 => s.spAligned = true ∧ write s.sp 72
  | 148 => read (r64 s .x0) 1352 8
  | 149 => s.spAligned = true ∧ write s.sp 80
  | 150 => s.spAligned = true ∧ read s.sp 64 8
  | 153 => read (r64 s .x0) 1360 8
  | 155 => s.spAligned = true ∧ write s.sp 88
  | 156 => read (r64 s .x0) 1344 8
  | 157 => s.spAligned = true ∧ write s.sp 96
  | 158 => s.spAligned = true ∧ read s.sp 56 8
  | 160 => s.spAligned = true ∧ write s.sp 104
  | 161 => s.spAligned = true
  | 162 => s.spAligned = true ∧ read s.sp 24 8
  | 165 => read (r64 s .x4) 8 8
  | 175 => write (r64 s .x4) 8
  | 177 => s.spAligned = true ∧ write s.sp 64
  | 179 => s.spAligned = true ∧ write s.sp 72
  | 180 => s.spAligned = true ∧ read s.sp 24 8
  | 181 => s.spAligned = true
  | 185 => s.spAligned = true ∧ read s.sp 24 8
  | 186 => read (r64 s .x3) 8 8
  | 187 => read (r64 s .x3) 16 8
  | 191 => s.spAligned = true ∧ read s.sp 16 8
  | 192 => s.spAligned = true ∧ read s.sp 48 8
  | 194 => read (r64 s .x4) 24 8
  | 195 => write (r64 s .x3) 16
  | 196 => s.spAligned = true ∧ read s.sp 40 8
  | 197 => write (r64 s .x3) 24
  | 198 => s.spAligned = true ∧ read s.sp 16 8
  | 199 => s.spAligned = true ∧ read s.sp 48 8
  | 201 => read (r64 s .x4) 128 8
  | 202 => s.spAligned = true ∧ write s.sp 64
  | 203 => s.spAligned = true
  | 205 => s.spAligned = true ∧ read s.sp 16 8
  | 206 => s.spAligned = true ∧ read s.sp 48 8
  | 209 => write (r64 s .x4) 128
  | 210 => write (r64 s .x4) 136
  | 211 => write (r64 s .x4) 152
  | 212 => write (r64 s .x4) 1624
  | 214 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 240
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => store s.sp 16 .x0
  | 3 => store s.sp 24 .x2
  | 4 => load .x3 (r64 s .x3) 0
  | 5 => store s.sp 32 .x3
  | 6 => load .x4 (r64 s .x1) 0
  | 7 => store s.sp 40 .x4
  | 8 => load .x4 (r64 s .x1) 8
  | 9 => store s.sp 48 .x4
  | 10 => load .x0 s.sp 16
  | 11 => load .x4 s.sp 48
  | 12 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 13 => load .x3 (r64 s .x4) 1520
  | 14 => (s.setPState (AddWithCarry64 (r64 s .x3) 1 false).2).setPC next
  | 15 => if s.pstate.z then s.setPC (base+360) else s.setPC next
  | 16 => store s.sp 88 .x3
  | 17 => load .x5 (r64 s .x0) 1312
  | 18 => write .x6 368
  | 19 => write .x3 ((r64 s .x3) * (r64 s .x6))
  | 20 => write .x3 ((r64 s .x3) + (r64 s .x5))
  | 21 => store s.sp 64 .x3
  | 22 => write .x3 ((r64 s .x3) + (r64 s .x0))
  | 23 => load .x6 (r64 s .x3) 312
  | 24 => store s.sp 72 .x6
  | 25 => load .x6 (r64 s .x3) 288
  | 26 => store s.sp 80 .x6
  | 27 => load .x6 s.sp 48
  | 28 => store s.sp 96 .x6
  | 29 => write .x6 ((r64 s .x6) + 1520)
  | 30 => store s.sp 104 .x6
  | 31 => load .x6 (r64 s .x4) 1528
  | 32 => store s.sp 176 .x6
  | 33 => load .x6 (r64 s .x4) 1544
  | 34 => store s.sp 184 .x6
  | 35 => load .x6 (r64 s .x4) 1464
  | 36 => store s.sp 192 .x6
  | 37 => load .x6 (r64 s .x3) 24
  | 38 => store s.sp 128 .x6
  | 39 => load .x6 (r64 s .x3) 96
  | 40 => store s.sp 136 .x6
  | 41 => load .x6 (r64 s .x3) 104
  | 42 => store s.sp 144 .x6
  | 43 => load .x6 (r64 s .x3) 0
  | 44 => write .x6 ((r64 s .x6) <<< 32)
  | 45 => load .x7 s.sp 88
  | 46 => write .x7 ((r64 s .x7) ||| (r64 s .x6))
  | 47 => store s.sp 224 .x7
  | 48 => write .x6 ((r64 s .x6) >>> 32)
  | 49 => store s.sp 152 .x6
  | 50 => write .x6 7
  | 51 => store s.sp 232 .x6
  | 52 => write .x6 18446744073709551615
  | 53 => store s.sp 168 .x6
  | 54 => load .x7 (r64 s .x3) 112
  | 55 => store s.sp 160 .x7
  | 56 => write .x6 0
  | 57 => store s.sp 112 .x6
  | 58 => (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next
  | 59 => if s.pstate.z then s.setPC (base+260) else s.setPC next
  | 60 => write .x6 368
  | 61 => write .x7 ((r64 s .x7) * (r64 s .x6))
  | 62 => write .x7 ((r64 s .x7) + (r64 s .x5))
  | 63 => write .x7 ((r64 s .x7) + 120)
  | 64 => store s.sp 112 .x7
  | 65 => write .x6 0
  | 66 => store s.sp 120 .x6
  | 67 => load .x6 (r64 s .x3) 32
  | 68 => write .x6 ((r64 s .x6) - 1)
  | 69 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 70 => if s.pstate.c then s.setPC (base+344) else s.setPC next
  | 71 => load .x6 (r64 s .x3) 56
  | 72 => (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next
  | 73 => if s.pstate.z then s.setPC (base+344) else s.setPC next
  | 74 => write .x7 184
  | 75 => write .x6 ((r64 s .x6) * (r64 s .x7))
  | 76 => load .x7 (r64 s .x0) 1328
  | 77 => write .x6 ((r64 s .x6) + (r64 s .x7))
  | 78 => store s.sp 120 .x6
  | 79 => write .x6 ((r64 s .x6) + (r64 s .x0))
  | 80 => load .x7 (r64 s .x6) 80
  | 81 => store s.sp 200 .x7
  | 82 => load .x7 (r64 s .x6) 88
  | 83 => store s.sp 208 .x7
  | 84 => load .x7 (r64 s .x6) 72
  | 85 => store s.sp 216 .x7
  | 86 => write .x1 (s.sp + 64)
  | 87 => load .x2 s.sp 24
  | 88 => (s.writeReg64 .lr next).setPC (base-3120)
  | 89 => s.setPC (base+40)
  | 90 => load .x3 (r64 s .x4) 16
  | 91 => (s.setPState (AddWithCarry64 (r64 s .x3) 1 false).2).setPC next
  | 92 => if s.pstate.z then s.setPC (base+660) else s.setPC next
  | 93 => write .x5 18446744073709551615
  | 94 => store (r64 s .x4) 16 .x5
  | 95 => store s.sp 64 .x3
  | 96 => load .x6 s.sp 48
  | 97 => store s.sp 72 .x6
  | 98 => write .x5 184
  | 99 => write .x3 ((r64 s .x3) * (r64 s .x5))
  | 100 => load .x5 (r64 s .x0) 1328
  | 101 => write .x3 ((r64 s .x3) + (r64 s .x5))
  | 102 => write .x3 ((r64 s .x3) + (r64 s .x0))
  | 103 => store s.sp 56 .x3
  | 104 => load .x5 (r64 s .x3) 8
  | 105 => write .x7 1680
  | 106 => write .x5 ((r64 s .x5) * (r64 s .x7))
  | 107 => load .x7 (r64 s .x0) 1296
  | 108 => write .x5 ((r64 s .x5) + (r64 s .x7))
  | 109 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next
  | 110 => if !s.pstate.z then s.setPC (base+792) else s.setPC next
  | 111 => write .x1 (s.sp + 64)
  | 112 => write .x2 (s.sp + 80)
  | 113 => (s.writeReg64 .lr next).setPC (base-76176)
  | 114 => load .x3 s.sp 80
  | 115 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 0)).setPC next
  | 116 => if s.pstate.z then s.setPC (base+580) else s.setPC next
  | 117 => load .x0 s.sp 16
  | 118 => load .x4 s.sp 56
  | 119 => load .x5 (r64 s .x0) 1296
  | 120 => write .x6 (r64 s .x3)
  | 121 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 122 => write .x5 8114
  | 123 => write .x5 (((r64 s .x5) &&& 18446744069414649855) ||| 2986016768)
  | 124 => write .x5 (((r64 s .x5) &&& 18446462603027808255) ||| 4294967296)
  | 125 => write .x6 ((r64 s .x6) * (r64 s .x5))
  | 126 => write .x6 ((r64 s .x6) <<< 27)
  | 127 => write .x6 ((r64 s .x6) >>> 32)
  | 128 => store (r64 s .x4) 8 .x6
  | 129 => write .x3 ((r64 s .x3) + (r64 s .x0))
  | 130 => load .x5 (r64 s .x3) 8
  | 131 => write .x5 ((r64 s .x5) &&& 1)
  | 132 => load .x6 (r64 s .x4) 72
  | 133 => write .x6 ((r64 s .x6) &&& 18446744073709551614)
  | 134 => write .x6 ((r64 s .x6) ||| (r64 s .x5))
  | 135 => store (r64 s .x4) 72 .x6
  | 136 => load .x5 (r64 s .x3) 48
  | 137 => store (r64 s .x4) 96 .x5
  | 138 => load .x5 (r64 s .x3) 56
  | 139 => store (r64 s .x4) 104 .x5
  | 140 => load .x5 (r64 s .x3) 32
  | 141 => store (r64 s .x4) 112 .x5
  | 142 => write .x1 (s.sp + 64)
  | 143 => (s.writeReg64 .lr next).setPC (base-52048)
  | 144 => s.setPC (base+792)
  | 145 => load .x0 s.sp 16
  | 146 => load .x3 s.sp 32
  | 147 => store s.sp 72 .x3
  | 148 => load .x3 (r64 s .x0) 1352
  | 149 => store s.sp 80 .x3
  | 150 => load .x4 s.sp 64
  | 151 => write .x3 ((r64 s .x3) * (r64 s .x4))
  | 152 => write .x3 ((r64 s .x3) <<< 6)
  | 153 => load .x4 (r64 s .x0) 1360
  | 154 => write .x3 ((r64 s .x3) + (r64 s .x4))
  | 155 => store s.sp 88 .x3
  | 156 => load .x4 (r64 s .x0) 1344
  | 157 => store s.sp 96 .x4
  | 158 => load .x4 s.sp 56
  | 159 => write .x4 ((r64 s .x4) - (r64 s .x0))
  | 160 => store s.sp 104 .x4
  | 161 => write .x1 (s.sp + 64)
  | 162 => load .x2 s.sp 24
  | 163 => (s.writeReg64 .lr next).setPC (base-17616)
  | 164 => s.setPC (base+792)
  | 165 => load .x3 (r64 s .x4) 8
  | 166 => write .x5 (r64 s .x3)
  | 167 => write .x5 ((r64 s .x5) &&& 1)
  | 168 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 169 => if s.pstate.z then s.setPC (base+792) else s.setPC next
  | 170 => write .x5 (r64 s .x3)
  | 171 => write .x5 ((r64 s .x5) &&& 256)
  | 172 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 173 => if !s.pstate.z then s.setPC (base+792) else s.setPC next
  | 174 => write .x3 ((r64 s .x3) ||| 256)
  | 175 => store (r64 s .x4) 8 .x3
  | 176 => write .x5 32
  | 177 => store s.sp 64 .x5
  | 178 => write .x5 9
  | 179 => store s.sp 72 .x5
  | 180 => load .x0 s.sp 24
  | 181 => write .x1 (s.sp + 64)
  | 182 => (s.writeReg64 .lr next).setPC (base-106160)
  | 183 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 184 => if !s.pstate.z then s.setPC (base+792) else s.setPC next
  | 185 => load .x3 s.sp 24
  | 186 => load .x5 (r64 s .x3) 8
  | 187 => load .x6 (r64 s .x3) 16
  | 188 => write .x3 ((r64 s .x3) + (r64 s .x5))
  | 189 => write .x3 ((r64 s .x3) + (r64 s .x6))
  | 190 => write .x3 ((r64 s .x3) - 32)
  | 191 => load .x0 s.sp 16
  | 192 => load .x4 s.sp 48
  | 193 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 194 => load .x5 (r64 s .x4) 24
  | 195 => store (r64 s .x3) 16 .x5
  | 196 => load .x5 s.sp 40
  | 197 => store (r64 s .x3) 24 .x5
  | 198 => load .x0 s.sp 16
  | 199 => load .x4 s.sp 48
  | 200 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 201 => load .x5 (r64 s .x4) 128
  | 202 => store s.sp 64 .x5
  | 203 => write .x1 (s.sp + 64)
  | 204 => (s.writeReg64 .lr next).setPC (base-107072)
  | 205 => load .x0 s.sp 16
  | 206 => load .x4 s.sp 48
  | 207 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 208 => write .x5 0
  | 209 => store (r64 s .x4) 128 .x5
  | 210 => store (r64 s .x4) 136 .x5
  | 211 => store (r64 s .x4) 152 .x5
  | 212 => store (r64 s .x4) 1624 .x5
  | 213 => write .x0 0
  | 214 =>
    let restored := (s.writeReg64 .sp (address s.sp 240)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 215 => s.setPC (r64 s .lr)
  | _ => s

@[simp] theorem scalarAt0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base 4
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    let f := s.sp - 240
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
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x3) 0) := rfl

@[simp] theorem scalarAt5 (base : Word) (s : State) : scalar base s 5 = (
    let next := address base 24
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 32 .x3) := rfl

@[simp] theorem scalarAt6 (base : Word) (s : State) : scalar base s 6 = (
    let next := address base 28
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base 32
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 40 .x4) := rfl

@[simp] theorem scalarAt8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base 36
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base 40
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 48 .x4) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base 44
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base 48
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base 52
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base 56
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x4) 1520) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base 60
    (s.setPState (AddWithCarry64 (r64 s .x3) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base 64
    if s.pstate.z then s.setPC (base+360) else s.setPC next) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base 68
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 88 .x3) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base 72
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1312) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base 76
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 368) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base 80
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base 84
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base 88
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x3) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base 92
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base 96
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 312) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base 100
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x6) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base 104
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 288) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x6) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x6) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + 1520)) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x6) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1528) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 176 .x6) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1544) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 184 .x6) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 1464) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 192 .x6) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base 152
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 24) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base 156
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x6) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base 160
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 96) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base 164
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 136 .x6) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base 168
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 104) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base 172
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x6) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base 176
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 0) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base 180
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base 184
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 88) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base 188
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base 192
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 224 .x7) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base 196
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 32)) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base 200
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 152 .x6) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base 204
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 7) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base 208
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 232 .x6) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base 212
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 18446744073709551615) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base 216
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 168 .x6) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base 220
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x3) 112) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base 224
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 160 .x7) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base 228
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base 232
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x6) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base 236
    (s.setPState (AddWithCarry64 (r64 s .x7) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base 240
    if s.pstate.z then s.setPC (base+260) else s.setPC next) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base 244
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 368) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base 248
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base 252
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base 256
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 120)) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base 260
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x7) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base 264
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base 268
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base 272
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 32) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base 276
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base 280
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base 284
    if s.pstate.c then s.setPC (base+344) else s.setPC next) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base 288
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 56) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base 292
    (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base 296
    if s.pstate.z then s.setPC (base+344) else s.setPC next) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base 300
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 184) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base 304
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base 308
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x0) 1328) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base 312
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base 316
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base 320
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base 324
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 80) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base 328
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 200 .x7) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base 332
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 88) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base 336
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 208 .x7) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base 340
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 72) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base 344
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 216 .x7) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base 348
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base 352
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x2 s.sp 24) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base 356
    (s.writeReg64 .lr next).setPC (base-3120)) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    s.setPC (base+40)) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base 364
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x4) 16) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base 368
    (s.setPState (AddWithCarry64 (r64 s .x3) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base 372
    if s.pstate.z then s.setPC (base+660) else s.setPC next) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base 376
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 18446744073709551615) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base 380
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 16 .x5) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base 384
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x3) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base 388
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 48) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base 392
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x6) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base 396
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 184) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base 400
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) * (r64 s .x5))) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base 404
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1328) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base 408
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base 412
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base 416
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x3) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base 420
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x3) 8) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base 424
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 1680) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base 428
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base 432
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x0) 1296) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base 436
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base 440
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x6))).setPC next) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base 444
    if !s.pstate.z then s.setPC (base+792) else s.setPC next) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base 448
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base 452
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 80)) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base 456
    (s.writeReg64 .lr next).setPC (base-76176)) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base 460
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 80) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base 464
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 0)).setPC next) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base 468
    if s.pstate.z then s.setPC (base+580) else s.setPC next) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base 472
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base 476
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base 480
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1296) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base 484
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x3)) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base 488
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base 492
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 8114) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base 496
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (((r64 s .x5) &&& 18446744069414649855) ||| 2986016768)) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base 500
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (((r64 s .x5) &&& 18446462603027808255) ||| 4294967296)) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base 504
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) * (r64 s .x5))) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base 508
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 27)) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base 512
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) >>> 32)) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base 516
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 8 .x6) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base 520
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base 524
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x3) 8) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base 528
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 1)) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base 532
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 72) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base 536
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 18446744073709551614)) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base 540
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base 544
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 72 .x6) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base 548
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x3) 48) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base 552
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 96 .x5) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base 556
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x3) 56) := rfl

@[simp] theorem scalarAt139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base 560
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 104 .x5) := rfl

@[simp] theorem scalarAt140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base 564
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x3) 32) := rfl

@[simp] theorem scalarAt141 (base : Word) (s : State) : scalar base s 141 = (
    let next := address base 568
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 112 .x5) := rfl

@[simp] theorem scalarAt142 (base : Word) (s : State) : scalar base s 142 = (
    let next := address base 572
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt143 (base : Word) (s : State) : scalar base s 143 = (
    let next := address base 576
    (s.writeReg64 .lr next).setPC (base-52048)) := rfl

@[simp] theorem scalarAt144 (base : Word) (s : State) : scalar base s 144 = (
    s.setPC (base+792)) := rfl

@[simp] theorem scalarAt145 (base : Word) (s : State) : scalar base s 145 = (
    let next := address base 584
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt146 (base : Word) (s : State) : scalar base s 146 = (
    let next := address base 588
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 32) := rfl

@[simp] theorem scalarAt147 (base : Word) (s : State) : scalar base s 147 = (
    let next := address base 592
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x3) := rfl

@[simp] theorem scalarAt148 (base : Word) (s : State) : scalar base s 148 = (
    let next := address base 596
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x0) 1352) := rfl

@[simp] theorem scalarAt149 (base : Word) (s : State) : scalar base s 149 = (
    let next := address base 600
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x3) := rfl

@[simp] theorem scalarAt150 (base : Word) (s : State) : scalar base s 150 = (
    let next := address base 604
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 64) := rfl

@[simp] theorem scalarAt151 (base : Word) (s : State) : scalar base s 151 = (
    let next := address base 608
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) * (r64 s .x4))) := rfl

@[simp] theorem scalarAt152 (base : Word) (s : State) : scalar base s 152 = (
    let next := address base 612
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) <<< 6)) := rfl

@[simp] theorem scalarAt153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base 616
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 1360) := rfl

@[simp] theorem scalarAt154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base 620
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base 624
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 88 .x3) := rfl

@[simp] theorem scalarAt156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base 628
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 1344) := rfl

@[simp] theorem scalarAt157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base 632
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x4) := rfl

@[simp] theorem scalarAt158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base 636
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base 640
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) - (r64 s .x0))) := rfl

@[simp] theorem scalarAt160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base 644
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x4) := rfl

@[simp] theorem scalarAt161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base 648
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt162 (base : Word) (s : State) : scalar base s 162 = (
    let next := address base 652
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x2 s.sp 24) := rfl

@[simp] theorem scalarAt163 (base : Word) (s : State) : scalar base s 163 = (
    let next := address base 656
    (s.writeReg64 .lr next).setPC (base-17616)) := rfl

@[simp] theorem scalarAt164 (base : Word) (s : State) : scalar base s 164 = (
    s.setPC (base+792)) := rfl

@[simp] theorem scalarAt165 (base : Word) (s : State) : scalar base s 165 = (
    let next := address base 664
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x4) 8) := rfl

@[simp] theorem scalarAt166 (base : Word) (s : State) : scalar base s 166 = (
    let next := address base 668
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x3)) := rfl

@[simp] theorem scalarAt167 (base : Word) (s : State) : scalar base s 167 = (
    let next := address base 672
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 1)) := rfl

@[simp] theorem scalarAt168 (base : Word) (s : State) : scalar base s 168 = (
    let next := address base 676
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt169 (base : Word) (s : State) : scalar base s 169 = (
    let next := address base 680
    if s.pstate.z then s.setPC (base+792) else s.setPC next) := rfl

@[simp] theorem scalarAt170 (base : Word) (s : State) : scalar base s 170 = (
    let next := address base 684
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x3)) := rfl

@[simp] theorem scalarAt171 (base : Word) (s : State) : scalar base s 171 = (
    let next := address base 688
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 256)) := rfl

@[simp] theorem scalarAt172 (base : Word) (s : State) : scalar base s 172 = (
    let next := address base 692
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt173 (base : Word) (s : State) : scalar base s 173 = (
    let next := address base 696
    if !s.pstate.z then s.setPC (base+792) else s.setPC next) := rfl

@[simp] theorem scalarAt174 (base : Word) (s : State) : scalar base s 174 = (
    let next := address base 700
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) ||| 256)) := rfl

@[simp] theorem scalarAt175 (base : Word) (s : State) : scalar base s 175 = (
    let next := address base 704
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 8 .x3) := rfl

@[simp] theorem scalarAt176 (base : Word) (s : State) : scalar base s 176 = (
    let next := address base 708
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 32) := rfl

@[simp] theorem scalarAt177 (base : Word) (s : State) : scalar base s 177 = (
    let next := address base 712
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt178 (base : Word) (s : State) : scalar base s 178 = (
    let next := address base 716
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 9) := rfl

@[simp] theorem scalarAt179 (base : Word) (s : State) : scalar base s 179 = (
    let next := address base 720
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x5) := rfl

@[simp] theorem scalarAt180 (base : Word) (s : State) : scalar base s 180 = (
    let next := address base 724
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 24) := rfl

@[simp] theorem scalarAt181 (base : Word) (s : State) : scalar base s 181 = (
    let next := address base 728
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt182 (base : Word) (s : State) : scalar base s 182 = (
    let next := address base 732
    (s.writeReg64 .lr next).setPC (base-106160)) := rfl

@[simp] theorem scalarAt183 (base : Word) (s : State) : scalar base s 183 = (
    let next := address base 736
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next) := rfl

@[simp] theorem scalarAt184 (base : Word) (s : State) : scalar base s 184 = (
    let next := address base 740
    if !s.pstate.z then s.setPC (base+792) else s.setPC next) := rfl

@[simp] theorem scalarAt185 (base : Word) (s : State) : scalar base s 185 = (
    let next := address base 744
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 24) := rfl

@[simp] theorem scalarAt186 (base : Word) (s : State) : scalar base s 186 = (
    let next := address base 748
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x3) 8) := rfl

@[simp] theorem scalarAt187 (base : Word) (s : State) : scalar base s 187 = (
    let next := address base 752
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x3) 16) := rfl

@[simp] theorem scalarAt188 (base : Word) (s : State) : scalar base s 188 = (
    let next := address base 756
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt189 (base : Word) (s : State) : scalar base s 189 = (
    let next := address base 760
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt190 (base : Word) (s : State) : scalar base s 190 = (
    let next := address base 764
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) - 32)) := rfl

@[simp] theorem scalarAt191 (base : Word) (s : State) : scalar base s 191 = (
    let next := address base 768
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt192 (base : Word) (s : State) : scalar base s 192 = (
    let next := address base 772
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt193 (base : Word) (s : State) : scalar base s 193 = (
    let next := address base 776
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt194 (base : Word) (s : State) : scalar base s 194 = (
    let next := address base 780
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x4) 24) := rfl

@[simp] theorem scalarAt195 (base : Word) (s : State) : scalar base s 195 = (
    let next := address base 784
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x3) 16 .x5) := rfl

@[simp] theorem scalarAt196 (base : Word) (s : State) : scalar base s 196 = (
    let next := address base 788
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 40) := rfl

@[simp] theorem scalarAt197 (base : Word) (s : State) : scalar base s 197 = (
    let next := address base 792
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x3) 24 .x5) := rfl

@[simp] theorem scalarAt198 (base : Word) (s : State) : scalar base s 198 = (
    let next := address base 796
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt199 (base : Word) (s : State) : scalar base s 199 = (
    let next := address base 800
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt200 (base : Word) (s : State) : scalar base s 200 = (
    let next := address base 804
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt201 (base : Word) (s : State) : scalar base s 201 = (
    let next := address base 808
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x4) 128) := rfl

@[simp] theorem scalarAt202 (base : Word) (s : State) : scalar base s 202 = (
    let next := address base 812
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt203 (base : Word) (s : State) : scalar base s 203 = (
    let next := address base 816
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 64)) := rfl

@[simp] theorem scalarAt204 (base : Word) (s : State) : scalar base s 204 = (
    let next := address base 820
    (s.writeReg64 .lr next).setPC (base-107072)) := rfl

@[simp] theorem scalarAt205 (base : Word) (s : State) : scalar base s 205 = (
    let next := address base 824
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt206 (base : Word) (s : State) : scalar base s 206 = (
    let next := address base 828
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 48) := rfl

@[simp] theorem scalarAt207 (base : Word) (s : State) : scalar base s 207 = (
    let next := address base 832
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt208 (base : Word) (s : State) : scalar base s 208 = (
    let next := address base 836
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 0) := rfl

@[simp] theorem scalarAt209 (base : Word) (s : State) : scalar base s 209 = (
    let next := address base 840
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 128 .x5) := rfl

@[simp] theorem scalarAt210 (base : Word) (s : State) : scalar base s 210 = (
    let next := address base 844
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 136 .x5) := rfl

@[simp] theorem scalarAt211 (base : Word) (s : State) : scalar base s 211 = (
    let next := address base 848
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 152 .x5) := rfl

@[simp] theorem scalarAt212 (base : Word) (s : State) : scalar base s 212 = (
    let next := address base 852
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 1624 .x5) := rfl

@[simp] theorem scalarAt213 (base : Word) (s : State) : scalar base s 213 = (
    let next := address base 856
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt214 (base : Word) (s : State) : scalar base s 214 = (
    let next := address base 860
    let restored := (s.writeReg64 .sp (address s.sp 240)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt215 (base : Word) (s : State) : scalar base s 215 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_teardown_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138, scalarAt139, scalarAt140, scalarAt141, scalarAt142, scalarAt143, scalarAt144, scalarAt145, scalarAt146, scalarAt147, scalarAt148, scalarAt149, scalarAt150, scalarAt151, scalarAt152, scalarAt153, scalarAt154, scalarAt155, scalarAt156, scalarAt157, scalarAt158, scalarAt159, scalarAt160, scalarAt161, scalarAt162, scalarAt163, scalarAt164, scalarAt165, scalarAt166, scalarAt167, scalarAt168, scalarAt169, scalarAt170, scalarAt171, scalarAt172, scalarAt173, scalarAt174, scalarAt175, scalarAt176, scalarAt177, scalarAt178, scalarAt179, scalarAt180, scalarAt181, scalarAt182, scalarAt183, scalarAt184, scalarAt185, scalarAt186, scalarAt187, scalarAt188, scalarAt189, scalarAt190, scalarAt191, scalarAt192, scalarAt193, scalarAt194, scalarAt195, scalarAt196, scalarAt197, scalarAt198, scalarAt199, scalarAt200, scalarAt201, scalarAt202, scalarAt203, scalarAt204, scalarAt205, scalarAt206, scalarAt207, scalarAt208, scalarAt209, scalarAt210, scalarAt211, scalarAt212, scalarAt213, scalarAt214, scalarAt215]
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


end Libp2p.ConnTeardown.ARM64
