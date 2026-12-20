import Models.RpcSubARM64
import Proofs.ShellSizeARM64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcSub.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp - 16) 0 ∧ write (s.sp - 16) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true
  | 3 => s.spAligned = true ∧ write s.sp 16
  | 4 => s.spAligned = true ∧ write s.sp 24
  | 5 => s.spAligned = true ∧ write s.sp 32
  | 6 => s.spAligned = true ∧ write s.sp 40
  | 7 => read (r64 s .x1) 0 8
  | 8 => read (r64 s .x0) 1328 8
  | 14 => read (r64 s .x4) 0 8
  | 17 => s.spAligned = true ∧ write s.sp 48
  | 18 => read (r64 s .x1) 8 8
  | 19 => s.spAligned = true ∧ write s.sp 56
  | 20 => read (r64 s .x1) 16 8
  | 21 => s.spAligned = true ∧ write s.sp 64
  | 23 => s.spAligned = true ∧ write s.sp 72
  | 24 => s.spAligned = true ∧ write s.sp 80
  | 25 => s.spAligned = true ∧ write s.sp 120
  | 26 => s.spAligned = true ∧ write s.sp 128
  | 27 => s.spAligned = true ∧ read s.sp 16 8
  | 28 => s.spAligned = true ∧ read s.sp 56 8
  | 32 => s.spAligned = true ∧ write s.sp 144
  | 33 => s.spAligned = true ∧ read s.sp 64 8
  | 34 => s.spAligned = true ∧ write s.sp 152
  | 35 => s.spAligned = true
  | 37 => s.spAligned = true ∧ read s.sp 144 8
  | 42 => s.spAligned = true ∧ read s.sp 56 8
  | 43 => s.spAligned = true ∧ read s.sp 64 8
  | 44 => s.spAligned = true ∧ read s.sp 184 8
  | 46 => s.spAligned = true ∧ write s.sp 64
  | 48 => s.spAligned = true ∧ write s.sp 56
  | 49 => s.spAligned = true ∧ read s.sp 152 8
  | 50 => s.spAligned = true ∧ read s.sp 160 8
  | 51 => s.spAligned = true ∧ read s.sp 168 8
  | 57 => s.spAligned = true ∧ write s.sp 120
  | 58 => s.spAligned = true ∧ read s.sp 176 8
  | 59 => s.spAligned = true ∧ write s.sp 128
  | 68 => s.spAligned = true ∧ write s.sp 72
  | 75 => s.spAligned = true ∧ write s.sp 80
  | 79 => s.spAligned = true ∧ read s.sp 80 8
  | 81 => s.spAligned = true ∧ write s.sp 80
  | 83 => s.spAligned = true ∧ read s.sp 128 8
  | 88 => s.spAligned = true ∧ read s.sp 16 8
  | 89 => s.spAligned = true ∧ read s.sp 120 8
  | 91 => s.spAligned = true
  | 92 => s.spAligned = true ∧ write s.sp 192
  | 93 => s.mem.canRead (r64 s .x4) 1 = true
  | 94 => s.mem.canWrite (r64 s .x5) 1 = true
  | 100 => s.spAligned = true
  | 101 => s.spAligned = true
  | 102 => s.spAligned = true
  | 104 => s.spAligned = true ∧ read s.sp 16 8
  | 105 => s.spAligned = true
  | 106 => s.spAligned = true
  | 108 => s.spAligned = true ∧ read s.sp 464 8
  | 111 => s.spAligned = true ∧ read s.sp 72 8
  | 114 => s.spAligned = true ∧ read s.sp 16 8
  | 115 => read (r64 s .x0) 1344 8
  | 117 => read (r64 s .x0) 1352 8
  | 121 => read (r64 s .x5) 0 8
  | 128 => s.spAligned = true ∧ read s.sp 16 8
  | 129 => s.spAligned = true ∧ read s.sp 24 8
  | 130 => read (r64 s .x1) 0 8
  | 131 => read (r64 s .x0) 1352 8
  | 135 => read (r64 s .x0) 1360 8
  | 138 => s.spAligned = true ∧ write s.sp 96
  | 141 => read (r64 s .x0) 1344 8
  | 144 => s.spAligned = true ∧ write s.sp 104
  | 145 => read (r64 s .x5) 0 8
  | 147 => s.spAligned = true ∧ read s.sp 72 8
  | 153 => s.spAligned = true ∧ write s.sp 56
  | 154 => s.spAligned = true ∧ read s.sp 32 8
  | 155 => s.spAligned = true
  | 156 => s.spAligned = true
  | 160 => s.spAligned = true ∧ read s.sp 72 8
  | 163 => s.spAligned = true ∧ read s.sp 464 8
  | 166 => s.spAligned = true ∧ read s.sp 104 8
  | 168 => write (r64 s .x4) 0
  | 170 => write (r64 s .x4) 8
  | 171 => s.spAligned = true ∧ read s.sp 128 8
  | 172 => write (r64 s .x4) 16
  | 173 => s.spAligned = true ∧ read s.sp 200 8
  | 174 => write (r64 s .x4) 24
  | 178 => write (r64 s .x5) 0
  | 185 => s.spAligned = true
  | 186 => s.spAligned = true ∧ read s.sp 128 8
  | 187 => s.mem.canRead (r64 s .x4) 1 = true
  | 188 => s.mem.canWrite (r64 s .x5) 1 = true
  | 194 => s.spAligned = true ∧ read s.sp 104 8
  | 195 => read (r64 s .x4) 312 8
  | 197 => write (r64 s .x4) 312
  | 198 => s.spAligned = true ∧ read s.sp 96 8
  | 199 => read (r64 s .x5) 0 8
  | 201 => s.spAligned = true ∧ read s.sp 80 8
  | 204 => write (r64 s .x5) 0
  | 206 => s.spAligned = true ∧ read s.sp 96 8
  | 207 => read (r64 s .x0) 0 8
  | 211 => s.spAligned = true ∧ read s.sp 104 8
  | 212 => s.spAligned = true ∧ read s.sp 40 8
  | 213 => s.spAligned = true ∧ read s.sp 16 8
  | 216 => s.spAligned = true ∧ read s.sp 96 8
  | 217 => s.spAligned = true ∧ read s.sp 104 8
  | 218 => read (r64 s .x0) 0 8
  | 222 => read (r64 s .x1) 296 8
  | 224 => write (r64 s .x1) 296
  | 226 => write (r64 s .x0) 0
  | 227 => read (r64 s .x1) 312 8
  | 229 => write (r64 s .x1) 312
  | 230 => read (r64 s .x1) 8 8
  | 231 => read (r64 s .x1) 288 8
  | 237 => write (r64 s .x1) 0
  | 239 => s.spAligned = true
  | 240 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 16
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => write .sp (s.sp - 624)
  | 3 => store s.sp 16 .x0
  | 4 => store s.sp 24 .x1
  | 5 => store s.sp 32 .x2
  | 6 => store s.sp 40 .x3
  | 7 => load .x5 (r64 s .x1) 0
  | 8 => load .x4 (r64 s .x0) 1328
  | 9 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 10 => write .x6 (r64 s .x5)
  | 11 => write .x7 184
  | 12 => write .x6 ((r64 s .x6) * (r64 s .x7))
  | 13 => write .x4 ((r64 s .x4) + (r64 s .x6))
  | 14 => load .x6 (r64 s .x4) 0
  | 15 => write .x6 ((r64 s .x6) <<< 32)
  | 16 => write .x6 ((r64 s .x6) ||| (r64 s .x5))
  | 17 => store s.sp 48 .x6
  | 18 => load .x4 (r64 s .x1) 8
  | 19 => store s.sp 56 .x4
  | 20 => load .x5 (r64 s .x1) 16
  | 21 => store s.sp 64 .x5
  | 22 => write .x6 0
  | 23 => store s.sp 72 .x6
  | 24 => store s.sp 80 .x6
  | 25 => store s.sp 120 .x6
  | 26 => store s.sp 128 .x6
  | 27 => load .x0 s.sp 16
  | 28 => load .x4 s.sp 56
  | 29 => write .x0 ((r64 s .x0) + (r64 s .x4))
  | 30 => write .x0 ((r64 s .x0) &&& 18446744073709551608)
  | 31 => write .x4 ((r64 s .x4) &&& 7)
  | 32 => store s.sp 144 .x4
  | 33 => load .x5 s.sp 64
  | 34 => store s.sp 152 .x5
  | 35 => write .x1 (s.sp + 144)
  | 36 => (s.writeReg64 .lr next).setPC (base-28896)
  | 37 => load .x4 s.sp 144
  | 38 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 39 => if s.pstate.z then s.setPC (base+332) else s.setPC next
  | 40 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next
  | 41 => if !s.pstate.z then s.setPC (base+952) else s.setPC next
  | 42 => load .x4 s.sp 56
  | 43 => load .x5 s.sp 64
  | 44 => load .x6 s.sp 184
  | 45 => write .x5 ((r64 s .x5) - (r64 s .x6))
  | 46 => store s.sp 64 .x5
  | 47 => write .x6 ((r64 s .x6) + (r64 s .x4))
  | 48 => store s.sp 56 .x6
  | 49 => load .x5 s.sp 152
  | 50 => load .x6 s.sp 160
  | 51 => load .x7 s.sp 168
  | 52 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next
  | 53 => if !s.pstate.z then s.setPC (base+244) else s.setPC next
  | 54 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 55 => if !s.pstate.z then s.setPC (base+108) else s.setPC next
  | 56 => write .x4 ((r64 s .x4) + (r64 s .x7))
  | 57 => store s.sp 120 .x4
  | 58 => load .x7 s.sp 176
  | 59 => store s.sp 128 .x7
  | 60 => s.setPC (base+108)
  | 61 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 62 => if !s.pstate.z then s.setPC (base+108) else s.setPC next
  | 63 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 64 => if !s.pstate.z then s.setPC (base+280) else s.setPC next
  | 65 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next
  | 66 => if s.pstate.z then s.setPC (base+272) else s.setPC next
  | 67 => write .x7 1
  | 68 => store s.sp 72 .x7
  | 69 => s.setPC (base+108)
  | 70 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next
  | 71 => if s.pstate.z then s.setPC (base+108) else s.setPC next
  | 72 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next
  | 73 => if !s.pstate.z then s.setPC (base+308) else s.setPC next
  | 74 => write .x7 24
  | 75 => store s.sp 80 .x7
  | 76 => s.setPC (base+108)
  | 77 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next
  | 78 => if !s.pstate.z then s.setPC (base+108) else s.setPC next
  | 79 => load .x7 s.sp 80
  | 80 => write .x7 ((r64 s .x7) ||| 16)
  | 81 => store s.sp 80 .x7
  | 82 => s.setPC (base+108)
  | 83 => load .x6 s.sp 128
  | 84 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 85 => if s.pstate.z then s.setPC (base+952) else s.setPC next
  | 86 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 257)).setPC next
  | 87 => if s.pstate.c then s.setPC (base+952) else s.setPC next
  | 88 => load .x4 s.sp 16
  | 89 => load .x5 s.sp 120
  | 90 => write .x4 ((r64 s .x4) + (r64 s .x5))
  | 91 => write .x5 (s.sp + 208)
  | 92 => store s.sp 192 .x6
  | 93 => write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)
  | 94 => (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next
  | 95 => write .x4 ((r64 s .x4) + 1)
  | 96 => write .x5 ((r64 s .x5) + 1)
  | 97 => write .x6 ((r64 s .x6) - 1)
  | 98 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 99 => if !s.pstate.z then s.setPC (base+372) else s.setPC next
  | 100 => write .x0 (s.sp + 208)
  | 101 => write .x1 (s.sp + 192)
  | 102 => write .x2 (s.sp + 200)
  | 103 => (s.writeReg64 .lr next).setPC (base-111504)
  | 104 => load .x0 s.sp 16
  | 105 => write .x1 (s.sp + 192)
  | 106 => write .x2 (s.sp + 464)
  | 107 => (s.writeReg64 .lr next).setPC (base-64880)
  | 108 => load .x4 s.sp 464
  | 109 => (s.setPState (AddWithCarry64 (r64 s .x4) 1 false).2).setPC next
  | 110 => if !s.pstate.z then s.setPC (base+512) else s.setPC next
  | 111 => load .x6 s.sp 72
  | 112 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 113 => if s.pstate.z then s.setPC (base+952) else s.setPC next
  | 114 => load .x0 s.sp 16
  | 115 => load .x5 (r64 s .x0) 1344
  | 116 => write .x5 ((r64 s .x5) + (r64 s .x0))
  | 117 => load .x6 (r64 s .x0) 1352
  | 118 => write .x4 0
  | 119 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 120 => if s.pstate.z then s.setPC (base+952) else s.setPC next
  | 121 => load .x7 (r64 s .x5) 0
  | 122 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next
  | 123 => if s.pstate.z then s.setPC (base+512) else s.setPC next
  | 124 => write .x5 ((r64 s .x5) + 456)
  | 125 => write .x4 ((r64 s .x4) + 1)
  | 126 => write .x6 ((r64 s .x6) - 1)
  | 127 => s.setPC (base+476)
  | 128 => load .x0 s.sp 16
  | 129 => load .x1 s.sp 24
  | 130 => load .x5 (r64 s .x1) 0
  | 131 => load .x6 (r64 s .x0) 1352
  | 132 => write .x5 ((r64 s .x5) * (r64 s .x6))
  | 133 => write .x5 ((r64 s .x5) + (r64 s .x4))
  | 134 => write .x5 ((r64 s .x5) <<< 6)
  | 135 => load .x6 (r64 s .x0) 1360
  | 136 => write .x5 ((r64 s .x5) + (r64 s .x6))
  | 137 => write .x5 ((r64 s .x5) + (r64 s .x0))
  | 138 => store s.sp 96 .x5
  | 139 => write .x7 456
  | 140 => write .x4 ((r64 s .x4) * (r64 s .x7))
  | 141 => load .x6 (r64 s .x0) 1344
  | 142 => write .x4 ((r64 s .x4) + (r64 s .x6))
  | 143 => write .x4 ((r64 s .x4) + (r64 s .x0))
  | 144 => store s.sp 104 .x4
  | 145 => load .x6 (r64 s .x5) 0
  | 146 => write .x6 ((r64 s .x6) &&& 1)
  | 147 => load .x7 s.sp 72
  | 148 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x7))).setPC next
  | 149 => if !s.pstate.z then s.setPC (base+612) else s.setPC next
  | 150 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next
  | 151 => if s.pstate.z then s.setPC (base+952) else s.setPC next
  | 152 => s.setPC (base+792)
  | 153 => store s.sp 56 .x7
  | 154 => load .x0 s.sp 32
  | 155 => write .x1 (s.sp + 176)
  | 156 => write .x2 (s.sp + 48)
  | 157 => (s.writeReg64 .lr next).setPC (base-54256)
  | 158 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next
  | 159 => if !s.pstate.z then s.setPC (base+956) else s.setPC next
  | 160 => load .x6 s.sp 72
  | 161 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 162 => if s.pstate.z then s.setPC (base+824) else s.setPC next
  | 163 => load .x6 s.sp 464
  | 164 => (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next
  | 165 => if !s.pstate.z then s.setPC (base+776) else s.setPC next
  | 166 => load .x4 s.sp 104
  | 167 => write .x7 1
  | 168 => store (r64 s .x4) 0 .x7
  | 169 => write .x7 0
  | 170 => store (r64 s .x4) 8 .x7
  | 171 => load .x6 s.sp 128
  | 172 => store (r64 s .x4) 16 .x6
  | 173 => load .x6 s.sp 200
  | 174 => store (r64 s .x4) 24 .x6
  | 175 => write .x5 (r64 s .x4)
  | 176 => write .x5 ((r64 s .x5) + 32)
  | 177 => write .x6 53
  | 178 => store (r64 s .x5) 0 .x7
  | 179 => write .x5 ((r64 s .x5) + 8)
  | 180 => write .x6 ((r64 s .x6) - 1)
  | 181 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 182 => if !s.pstate.z then s.setPC (base+712) else s.setPC next
  | 183 => write .x5 (r64 s .x4)
  | 184 => write .x5 ((r64 s .x5) + 32)
  | 185 => write .x4 (s.sp + 208)
  | 186 => load .x6 s.sp 128
  | 187 => write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)
  | 188 => (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next
  | 189 => write .x4 ((r64 s .x4) + 1)
  | 190 => write .x5 ((r64 s .x5) + 1)
  | 191 => write .x6 ((r64 s .x6) - 1)
  | 192 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 193 => if !s.pstate.z then s.setPC (base+748) else s.setPC next
  | 194 => load .x4 s.sp 104
  | 195 => load .x5 (r64 s .x4) 312
  | 196 => write .x5 ((r64 s .x5) + 1)
  | 197 => store (r64 s .x4) 312 .x5
  | 198 => load .x5 s.sp 96
  | 199 => load .x6 (r64 s .x5) 0
  | 200 => write .x6 ((r64 s .x6) &&& 18446744073709551591)
  | 201 => load .x7 s.sp 80
  | 202 => write .x6 ((r64 s .x6) ||| (r64 s .x7))
  | 203 => write .x6 ((r64 s .x6) ||| 1)
  | 204 => store (r64 s .x5) 0 .x6
  | 205 => s.setPC (base+952)
  | 206 => load .x0 s.sp 96
  | 207 => load .x6 (r64 s .x0) 0
  | 208 => write .x6 ((r64 s .x6) &&& 2)
  | 209 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 210 => if s.pstate.z then s.setPC (base+864) else s.setPC next
  | 211 => load .x1 s.sp 104
  | 212 => load .x2 s.sp 40
  | 213 => load .x3 s.sp 16
  | 214 => write .x3 ((r64 s .x3) + 920)
  | 215 => (s.writeReg64 .lr next).setPC (base-47984)
  | 216 => load .x0 s.sp 96
  | 217 => load .x1 s.sp 104
  | 218 => load .x4 (r64 s .x0) 0
  | 219 => write .x5 (r64 s .x4)
  | 220 => write .x5 ((r64 s .x5) >>> 2)
  | 221 => write .x5 ((r64 s .x5) &&& 1)
  | 222 => load .x6 (r64 s .x1) 296
  | 223 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 224 => store (r64 s .x1) 296 .x6
  | 225 => write .x4 ((r64 s .x4) &&& 18446744073709551584)
  | 226 => store (r64 s .x0) 0 .x4
  | 227 => load .x5 (r64 s .x1) 312
  | 228 => write .x5 ((r64 s .x5) - 1)
  | 229 => store (r64 s .x1) 312 .x5
  | 230 => load .x4 (r64 s .x1) 8
  | 231 => load .x7 (r64 s .x1) 288
  | 232 => write .x4 ((r64 s .x4) ||| (r64 s .x7))
  | 233 => write .x4 ((r64 s .x4) ||| (r64 s .x6))
  | 234 => write .x4 ((r64 s .x4) ||| (r64 s .x5))
  | 235 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 236 => if !s.pstate.z then s.setPC (base+952) else s.setPC next
  | 237 => store (r64 s .x1) 0 .x4
  | 238 => write .x0 0
  | 239 => write .sp (s.sp + 624)
  | 240 =>
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 241 => s.setPC (r64 s .lr)
  | _ => s

@[simp] theorem scalarAt0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base 4
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    let f := s.sp - 16
    ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next) := rfl

@[simp] theorem scalarAt1 (base : Word) (s : State) : scalar base s 1 = (
    let next := address base 8
    let write := fun r w => (s.writeReg64 r w).setPC next
    write (.gpr 29) s.sp) := rfl

@[simp] theorem scalarAt2 (base : Word) (s : State) : scalar base s 2 = (
    let next := address base 12
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .sp (s.sp - 624)) := rfl

@[simp] theorem scalarAt3 (base : Word) (s : State) : scalar base s 3 = (
    let next := address base 16
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 16 .x0) := rfl

@[simp] theorem scalarAt4 (base : Word) (s : State) : scalar base s 4 = (
    let next := address base 20
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 24 .x1) := rfl

@[simp] theorem scalarAt5 (base : Word) (s : State) : scalar base s 5 = (
    let next := address base 24
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 32 .x2) := rfl

@[simp] theorem scalarAt6 (base : Word) (s : State) : scalar base s 6 = (
    let next := address base 28
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 40 .x3) := rfl

@[simp] theorem scalarAt7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base 32
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base 36
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 1328) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base 40
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base 44
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 (r64 s .x5)) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base 48
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 184) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base 52
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base 56
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base 60
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x4) 0) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base 64
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base 68
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base 72
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 48 .x6) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base 76
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base 80
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x4) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base 84
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 16) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base 88
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base 92
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 0) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base 96
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x6) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base 100
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x6) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base 104
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x6) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) &&& 7)) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x4) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 64) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 152 .x5) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 144)) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    (s.writeReg64 .lr next).setPC (base-28896)) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base 152
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 144) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base 156
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base 160
    if s.pstate.z then s.setPC (base+332) else s.setPC next) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base 164
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base 168
    if !s.pstate.z then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base 172
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base 176
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 64) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base 180
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 184) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base 184
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) - (r64 s .x6))) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base 188
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base 192
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base 196
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x6) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base 200
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 152) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base 204
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 160) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base 208
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 168) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base 212
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base 216
    if !s.pstate.z then s.setPC (base+244) else s.setPC next) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base 220
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base 224
    if !s.pstate.z then s.setPC (base+108) else s.setPC next) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base 228
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base 232
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x4) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base 236
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 176) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base 240
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x7) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    s.setPC (base+108)) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base 248
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base 252
    if !s.pstate.z then s.setPC (base+108) else s.setPC next) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base 256
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base 260
    if !s.pstate.z then s.setPC (base+280) else s.setPC next) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base 264
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base 268
    if s.pstate.z then s.setPC (base+272) else s.setPC next) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base 272
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 1) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base 276
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x7) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    s.setPC (base+108)) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base 284
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base 288
    if s.pstate.z then s.setPC (base+108) else s.setPC next) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base 292
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base 296
    if !s.pstate.z then s.setPC (base+308) else s.setPC next) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base 300
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 24) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base 304
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x7) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    s.setPC (base+108)) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base 312
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base 316
    if !s.pstate.z then s.setPC (base+108) else s.setPC next) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base 320
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 80) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base 324
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) ||| 16)) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base 328
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x7) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    s.setPC (base+108)) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base 336
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base 340
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base 344
    if s.pstate.z then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base 348
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 257)).setPC next) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base 352
    if s.pstate.c then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base 356
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 16) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base 360
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 120) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base 364
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base 368
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (s.sp + 208)) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base 372
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 192 .x6) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base 376
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base 380
    (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base 384
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base 388
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base 392
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base 396
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base 400
    if !s.pstate.z then s.setPC (base+372) else s.setPC next) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base 404
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (s.sp + 208)) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base 408
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 192)) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base 412
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 200)) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base 416
    (s.writeReg64 .lr next).setPC (base-111504)) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base 420
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base 424
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 192)) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base 428
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 464)) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base 432
    (s.writeReg64 .lr next).setPC (base-64880)) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base 436
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 464) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base 440
    (s.setPState (AddWithCarry64 (r64 s .x4) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base 444
    if !s.pstate.z then s.setPC (base+512) else s.setPC next) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base 448
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 72) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base 452
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base 456
    if s.pstate.z then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base 460
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base 464
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1344) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base 468
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base 472
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1352) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base 476
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 0) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base 480
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base 484
    if s.pstate.z then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base 488
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x5) 0) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base 492
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base 496
    if s.pstate.z then s.setPC (base+512) else s.setPC next) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base 500
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 456)) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base 504
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base 508
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    s.setPC (base+476)) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base 516
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base 520
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 24) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base 524
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base 528
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1352) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base 532
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) * (r64 s .x6))) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base 536
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base 540
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) <<< 6)) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base 544
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1360) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base 548
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base 552
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base 556
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x5) := rfl

@[simp] theorem scalarAt139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base 560
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 456) := rfl

@[simp] theorem scalarAt140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base 564
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt141 (base : Word) (s : State) : scalar base s 141 = (
    let next := address base 568
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1344) := rfl

@[simp] theorem scalarAt142 (base : Word) (s : State) : scalar base s 142 = (
    let next := address base 572
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt143 (base : Word) (s : State) : scalar base s 143 = (
    let next := address base 576
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt144 (base : Word) (s : State) : scalar base s 144 = (
    let next := address base 580
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x4) := rfl

@[simp] theorem scalarAt145 (base : Word) (s : State) : scalar base s 145 = (
    let next := address base 584
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x5) 0) := rfl

@[simp] theorem scalarAt146 (base : Word) (s : State) : scalar base s 146 = (
    let next := address base 588
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 1)) := rfl

@[simp] theorem scalarAt147 (base : Word) (s : State) : scalar base s 147 = (
    let next := address base 592
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 72) := rfl

@[simp] theorem scalarAt148 (base : Word) (s : State) : scalar base s 148 = (
    let next := address base 596
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x7))).setPC next) := rfl

@[simp] theorem scalarAt149 (base : Word) (s : State) : scalar base s 149 = (
    let next := address base 600
    if !s.pstate.z then s.setPC (base+612) else s.setPC next) := rfl

@[simp] theorem scalarAt150 (base : Word) (s : State) : scalar base s 150 = (
    let next := address base 604
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next) := rfl

@[simp] theorem scalarAt151 (base : Word) (s : State) : scalar base s 151 = (
    let next := address base 608
    if s.pstate.z then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt152 (base : Word) (s : State) : scalar base s 152 = (
    s.setPC (base+792)) := rfl

@[simp] theorem scalarAt153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base 616
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x7) := rfl

@[simp] theorem scalarAt154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base 620
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 32) := rfl

@[simp] theorem scalarAt155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base 624
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 176)) := rfl

@[simp] theorem scalarAt156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base 628
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 48)) := rfl

@[simp] theorem scalarAt157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base 632
    (s.writeReg64 .lr next).setPC (base-54256)) := rfl

@[simp] theorem scalarAt158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base 636
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) 0)).setPC next) := rfl

@[simp] theorem scalarAt159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base 640
    if !s.pstate.z then s.setPC (base+956) else s.setPC next) := rfl

@[simp] theorem scalarAt160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base 644
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 72) := rfl

@[simp] theorem scalarAt161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base 648
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt162 (base : Word) (s : State) : scalar base s 162 = (
    let next := address base 652
    if s.pstate.z then s.setPC (base+824) else s.setPC next) := rfl

@[simp] theorem scalarAt163 (base : Word) (s : State) : scalar base s 163 = (
    let next := address base 656
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 464) := rfl

@[simp] theorem scalarAt164 (base : Word) (s : State) : scalar base s 164 = (
    let next := address base 660
    (s.setPState (AddWithCarry64 (r64 s .x6) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt165 (base : Word) (s : State) : scalar base s 165 = (
    let next := address base 664
    if !s.pstate.z then s.setPC (base+776) else s.setPC next) := rfl

@[simp] theorem scalarAt166 (base : Word) (s : State) : scalar base s 166 = (
    let next := address base 668
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 104) := rfl

@[simp] theorem scalarAt167 (base : Word) (s : State) : scalar base s 167 = (
    let next := address base 672
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 1) := rfl

@[simp] theorem scalarAt168 (base : Word) (s : State) : scalar base s 168 = (
    let next := address base 676
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 0 .x7) := rfl

@[simp] theorem scalarAt169 (base : Word) (s : State) : scalar base s 169 = (
    let next := address base 680
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 0) := rfl

@[simp] theorem scalarAt170 (base : Word) (s : State) : scalar base s 170 = (
    let next := address base 684
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 8 .x7) := rfl

@[simp] theorem scalarAt171 (base : Word) (s : State) : scalar base s 171 = (
    let next := address base 688
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt172 (base : Word) (s : State) : scalar base s 172 = (
    let next := address base 692
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 16 .x6) := rfl

@[simp] theorem scalarAt173 (base : Word) (s : State) : scalar base s 173 = (
    let next := address base 696
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 200) := rfl

@[simp] theorem scalarAt174 (base : Word) (s : State) : scalar base s 174 = (
    let next := address base 700
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 24 .x6) := rfl

@[simp] theorem scalarAt175 (base : Word) (s : State) : scalar base s 175 = (
    let next := address base 704
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x4)) := rfl

@[simp] theorem scalarAt176 (base : Word) (s : State) : scalar base s 176 = (
    let next := address base 708
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 32)) := rfl

@[simp] theorem scalarAt177 (base : Word) (s : State) : scalar base s 177 = (
    let next := address base 712
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 53) := rfl

@[simp] theorem scalarAt178 (base : Word) (s : State) : scalar base s 178 = (
    let next := address base 716
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x5) 0 .x7) := rfl

@[simp] theorem scalarAt179 (base : Word) (s : State) : scalar base s 179 = (
    let next := address base 720
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 8)) := rfl

@[simp] theorem scalarAt180 (base : Word) (s : State) : scalar base s 180 = (
    let next := address base 724
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt181 (base : Word) (s : State) : scalar base s 181 = (
    let next := address base 728
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt182 (base : Word) (s : State) : scalar base s 182 = (
    let next := address base 732
    if !s.pstate.z then s.setPC (base+712) else s.setPC next) := rfl

@[simp] theorem scalarAt183 (base : Word) (s : State) : scalar base s 183 = (
    let next := address base 736
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x4)) := rfl

@[simp] theorem scalarAt184 (base : Word) (s : State) : scalar base s 184 = (
    let next := address base 740
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 32)) := rfl

@[simp] theorem scalarAt185 (base : Word) (s : State) : scalar base s 185 = (
    let next := address base 744
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (s.sp + 208)) := rfl

@[simp] theorem scalarAt186 (base : Word) (s : State) : scalar base s 186 = (
    let next := address base 748
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt187 (base : Word) (s : State) : scalar base s 187 = (
    let next := address base 752
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)) := rfl

@[simp] theorem scalarAt188 (base : Word) (s : State) : scalar base s 188 = (
    let next := address base 756
    (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next) := rfl

@[simp] theorem scalarAt189 (base : Word) (s : State) : scalar base s 189 = (
    let next := address base 760
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt190 (base : Word) (s : State) : scalar base s 190 = (
    let next := address base 764
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt191 (base : Word) (s : State) : scalar base s 191 = (
    let next := address base 768
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt192 (base : Word) (s : State) : scalar base s 192 = (
    let next := address base 772
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt193 (base : Word) (s : State) : scalar base s 193 = (
    let next := address base 776
    if !s.pstate.z then s.setPC (base+748) else s.setPC next) := rfl

@[simp] theorem scalarAt194 (base : Word) (s : State) : scalar base s 194 = (
    let next := address base 780
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 104) := rfl

@[simp] theorem scalarAt195 (base : Word) (s : State) : scalar base s 195 = (
    let next := address base 784
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x4) 312) := rfl

@[simp] theorem scalarAt196 (base : Word) (s : State) : scalar base s 196 = (
    let next := address base 788
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt197 (base : Word) (s : State) : scalar base s 197 = (
    let next := address base 792
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 312 .x5) := rfl

@[simp] theorem scalarAt198 (base : Word) (s : State) : scalar base s 198 = (
    let next := address base 796
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 96) := rfl

@[simp] theorem scalarAt199 (base : Word) (s : State) : scalar base s 199 = (
    let next := address base 800
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x5) 0) := rfl

@[simp] theorem scalarAt200 (base : Word) (s : State) : scalar base s 200 = (
    let next := address base 804
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 18446744073709551591)) := rfl

@[simp] theorem scalarAt201 (base : Word) (s : State) : scalar base s 201 = (
    let next := address base 808
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 80) := rfl

@[simp] theorem scalarAt202 (base : Word) (s : State) : scalar base s 202 = (
    let next := address base 812
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) ||| (r64 s .x7))) := rfl

@[simp] theorem scalarAt203 (base : Word) (s : State) : scalar base s 203 = (
    let next := address base 816
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) ||| 1)) := rfl

@[simp] theorem scalarAt204 (base : Word) (s : State) : scalar base s 204 = (
    let next := address base 820
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x5) 0 .x6) := rfl

@[simp] theorem scalarAt205 (base : Word) (s : State) : scalar base s 205 = (
    s.setPC (base+952)) := rfl

@[simp] theorem scalarAt206 (base : Word) (s : State) : scalar base s 206 = (
    let next := address base 828
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 96) := rfl

@[simp] theorem scalarAt207 (base : Word) (s : State) : scalar base s 207 = (
    let next := address base 832
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 0) := rfl

@[simp] theorem scalarAt208 (base : Word) (s : State) : scalar base s 208 = (
    let next := address base 836
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 2)) := rfl

@[simp] theorem scalarAt209 (base : Word) (s : State) : scalar base s 209 = (
    let next := address base 840
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt210 (base : Word) (s : State) : scalar base s 210 = (
    let next := address base 844
    if s.pstate.z then s.setPC (base+864) else s.setPC next) := rfl

@[simp] theorem scalarAt211 (base : Word) (s : State) : scalar base s 211 = (
    let next := address base 848
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 104) := rfl

@[simp] theorem scalarAt212 (base : Word) (s : State) : scalar base s 212 = (
    let next := address base 852
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x2 s.sp 40) := rfl

@[simp] theorem scalarAt213 (base : Word) (s : State) : scalar base s 213 = (
    let next := address base 856
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 s.sp 16) := rfl

@[simp] theorem scalarAt214 (base : Word) (s : State) : scalar base s 214 = (
    let next := address base 860
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) + 920)) := rfl

@[simp] theorem scalarAt215 (base : Word) (s : State) : scalar base s 215 = (
    let next := address base 864
    (s.writeReg64 .lr next).setPC (base-47984)) := rfl

@[simp] theorem scalarAt216 (base : Word) (s : State) : scalar base s 216 = (
    let next := address base 868
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 96) := rfl

@[simp] theorem scalarAt217 (base : Word) (s : State) : scalar base s 217 = (
    let next := address base 872
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 104) := rfl

@[simp] theorem scalarAt218 (base : Word) (s : State) : scalar base s 218 = (
    let next := address base 876
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 0) := rfl

@[simp] theorem scalarAt219 (base : Word) (s : State) : scalar base s 219 = (
    let next := address base 880
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x4)) := rfl

@[simp] theorem scalarAt220 (base : Word) (s : State) : scalar base s 220 = (
    let next := address base 884
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 2)) := rfl

@[simp] theorem scalarAt221 (base : Word) (s : State) : scalar base s 221 = (
    let next := address base 888
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) &&& 1)) := rfl

@[simp] theorem scalarAt222 (base : Word) (s : State) : scalar base s 222 = (
    let next := address base 892
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x1) 296) := rfl

@[simp] theorem scalarAt223 (base : Word) (s : State) : scalar base s 223 = (
    let next := address base 896
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt224 (base : Word) (s : State) : scalar base s 224 = (
    let next := address base 900
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x1) 296 .x6) := rfl

@[simp] theorem scalarAt225 (base : Word) (s : State) : scalar base s 225 = (
    let next := address base 904
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) &&& 18446744073709551584)) := rfl

@[simp] theorem scalarAt226 (base : Word) (s : State) : scalar base s 226 = (
    let next := address base 908
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x0) 0 .x4) := rfl

@[simp] theorem scalarAt227 (base : Word) (s : State) : scalar base s 227 = (
    let next := address base 912
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 312) := rfl

@[simp] theorem scalarAt228 (base : Word) (s : State) : scalar base s 228 = (
    let next := address base 916
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) - 1)) := rfl

@[simp] theorem scalarAt229 (base : Word) (s : State) : scalar base s 229 = (
    let next := address base 920
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x1) 312 .x5) := rfl

@[simp] theorem scalarAt230 (base : Word) (s : State) : scalar base s 230 = (
    let next := address base 924
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt231 (base : Word) (s : State) : scalar base s 231 = (
    let next := address base 928
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x1) 288) := rfl

@[simp] theorem scalarAt232 (base : Word) (s : State) : scalar base s 232 = (
    let next := address base 932
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) ||| (r64 s .x7))) := rfl

@[simp] theorem scalarAt233 (base : Word) (s : State) : scalar base s 233 = (
    let next := address base 936
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt234 (base : Word) (s : State) : scalar base s 234 = (
    let next := address base 940
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) ||| (r64 s .x5))) := rfl

@[simp] theorem scalarAt235 (base : Word) (s : State) : scalar base s 235 = (
    let next := address base 944
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt236 (base : Word) (s : State) : scalar base s 236 = (
    let next := address base 948
    if !s.pstate.z then s.setPC (base+952) else s.setPC next) := rfl

@[simp] theorem scalarAt237 (base : Word) (s : State) : scalar base s 237 = (
    let next := address base 952
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x1) 0 .x4) := rfl

@[simp] theorem scalarAt238 (base : Word) (s : State) : scalar base s 238 = (
    let next := address base 956
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt239 (base : Word) (s : State) : scalar base s 239 = (
    let next := address base 960
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .sp (s.sp + 624)) := rfl

@[simp] theorem scalarAt240 (base : Word) (s : State) : scalar base s 240 = (
    let next := address base 964
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt241 (base : Word) (s : State) : scalar base s 241 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_rpc_sub_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138, scalarAt139, scalarAt140, scalarAt141, scalarAt142, scalarAt143, scalarAt144, scalarAt145, scalarAt146, scalarAt147, scalarAt148, scalarAt149, scalarAt150, scalarAt151, scalarAt152, scalarAt153, scalarAt154, scalarAt155, scalarAt156, scalarAt157, scalarAt158, scalarAt159, scalarAt160, scalarAt161, scalarAt162, scalarAt163, scalarAt164, scalarAt165, scalarAt166, scalarAt167, scalarAt168, scalarAt169, scalarAt170, scalarAt171, scalarAt172, scalarAt173, scalarAt174, scalarAt175, scalarAt176, scalarAt177, scalarAt178, scalarAt179, scalarAt180, scalarAt181, scalarAt182, scalarAt183, scalarAt184, scalarAt185, scalarAt186, scalarAt187, scalarAt188, scalarAt189, scalarAt190, scalarAt191, scalarAt192, scalarAt193, scalarAt194, scalarAt195, scalarAt196, scalarAt197, scalarAt198, scalarAt199, scalarAt200, scalarAt201, scalarAt202, scalarAt203, scalarAt204, scalarAt205, scalarAt206, scalarAt207, scalarAt208, scalarAt209, scalarAt210, scalarAt211, scalarAt212, scalarAt213, scalarAt214, scalarAt215, scalarAt216, scalarAt217, scalarAt218, scalarAt219, scalarAt220, scalarAt221, scalarAt222, scalarAt223, scalarAt224, scalarAt225, scalarAt226, scalarAt227, scalarAt228, scalarAt229, scalarAt230, scalarAt231, scalarAt232, scalarAt233, scalarAt234, scalarAt235, scalarAt236, scalarAt237, scalarAt238, scalarAt239, scalarAt240, scalarAt241]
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


end Libp2p.RpcSub.ARM64
