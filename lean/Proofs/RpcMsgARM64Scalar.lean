import Models.RpcMsgARM64
import Proofs.ShellSizeARM64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcMsg.ARM64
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
  | 25 => s.spAligned = true ∧ write s.sp 88
  | 26 => s.spAligned = true ∧ write s.sp 120
  | 27 => s.spAligned = true ∧ write s.sp 128
  | 28 => s.spAligned = true ∧ read s.sp 16 8
  | 29 => s.spAligned = true ∧ read s.sp 56 8
  | 33 => s.spAligned = true ∧ write s.sp 144
  | 34 => s.spAligned = true ∧ read s.sp 64 8
  | 35 => s.spAligned = true ∧ write s.sp 152
  | 36 => s.spAligned = true
  | 38 => s.spAligned = true ∧ read s.sp 144 8
  | 43 => s.spAligned = true ∧ read s.sp 56 8
  | 44 => s.spAligned = true ∧ read s.sp 64 8
  | 45 => s.spAligned = true ∧ read s.sp 184 8
  | 47 => s.spAligned = true ∧ write s.sp 64
  | 49 => s.spAligned = true ∧ write s.sp 56
  | 50 => s.spAligned = true ∧ read s.sp 152 8
  | 51 => s.spAligned = true ∧ read s.sp 160 8
  | 52 => s.spAligned = true ∧ read s.sp 168 8
  | 58 => s.spAligned = true ∧ write s.sp 120
  | 59 => s.spAligned = true ∧ read s.sp 176 8
  | 60 => s.spAligned = true ∧ write s.sp 128
  | 67 => s.spAligned = true ∧ write s.sp 72
  | 68 => s.spAligned = true ∧ read s.sp 176 8
  | 69 => s.spAligned = true ∧ write s.sp 80
  | 74 => s.spAligned = true ∧ write s.sp 88
  | 76 => s.spAligned = true ∧ read s.sp 128 8
  | 81 => s.spAligned = true ∧ read s.sp 16 8
  | 82 => s.spAligned = true ∧ read s.sp 120 8
  | 84 => s.spAligned = true
  | 85 => s.spAligned = true ∧ write s.sp 192
  | 86 => s.mem.canRead (r64 s .x4) 1 = true
  | 87 => s.mem.canWrite (r64 s .x5) 1 = true
  | 93 => s.spAligned = true
  | 94 => s.spAligned = true
  | 95 => s.spAligned = true
  | 97 => s.spAligned = true ∧ read s.sp 16 8
  | 98 => s.spAligned = true
  | 99 => s.spAligned = true
  | 101 => s.spAligned = true ∧ read s.sp 464 8
  | 104 => s.spAligned = true ∧ read s.sp 16 8
  | 105 => read (r64 s .x0) 1344 8
  | 110 => read (r64 s .x6) 8 8
  | 114 => s.spAligned = true ∧ read s.sp 88 8
  | 117 => s.spAligned = true ∧ read s.sp 80 8
  | 118 => read (r64 s .x0) 696 8
  | 121 => s.spAligned = true ∧ read s.sp 24 8
  | 122 => read (r64 s .x1) 0 8
  | 123 => s.spAligned = true ∧ write s.sp 96
  | 124 => s.spAligned = true ∧ read s.sp 464 8
  | 125 => s.spAligned = true ∧ write s.sp 104
  | 127 => s.spAligned = true ∧ write s.sp 112
  | 128 => s.spAligned = true
  | 131 => read (r64 s .x0) 1424 8
  | 133 => read (r64 s .x0) 1432 8
  | 137 => read (r64 s .x5) 0 8
  | 146 => s.spAligned = true ∧ write s.sp 96
  | 150 => s.spAligned = true ∧ write s.sp 104
  | 151 => s.spAligned = true ∧ read s.sp 32 8
  | 152 => read (r64 s .x1) 0 8
  | 153 => read (r64 s .x1) 8 8
  | 154 => read (r64 s .x1) 16 8
  | 157 => s.spAligned = true ∧ read s.sp 128 8
  | 165 => s.spAligned = true ∧ write s.sp 480
  | 166 => s.spAligned = true ∧ write s.sp 488
  | 168 => s.spAligned = true ∧ write s.sp 496
  | 169 => s.spAligned = true ∧ read s.sp 16 8
  | 170 => s.spAligned = true
  | 171 => s.spAligned = true
  | 173 => s.spAligned = true ∧ read s.sp 472 8
  | 176 => s.spAligned = true ∧ read s.sp 16 8
  | 178 => s.spAligned = true ∧ read s.sp 80 8
  | 181 => s.spAligned = true ∧ read s.sp 72 8
  | 183 => s.mem.canRead (r64 s .x4) 1 = true
  | 184 => s.mem.canWrite (r64 s .x5) 1 = true
  | 190 => s.spAligned = true ∧ read s.sp 96 8
  | 191 => s.spAligned = true ∧ read s.sp 104 8
  | 196 => write (r64 s .x4) 0
  | 197 => s.spAligned = true ∧ read s.sp 24 8
  | 198 => read (r64 s .x1) 0 8
  | 199 => write (r64 s .x4) 8
  | 200 => s.spAligned = true ∧ read s.sp 464 8
  | 201 => write (r64 s .x4) 16
  | 202 => s.spAligned = true ∧ read s.sp 472 8
  | 203 => write (r64 s .x4) 24
  | 204 => s.spAligned = true ∧ read s.sp 80 8
  | 205 => write (r64 s .x4) 32
  | 206 => s.spAligned = true ∧ read s.sp 40 8
  | 207 => read (r64 s .x1) 0 8
  | 208 => write (r64 s .x4) 40
  | 210 => write (r64 s .x4) 48
  | 211 => write (r64 s .x4) 56
  | 212 => write (r64 s .x4) 64
  | 213 => write (r64 s .x4) 72
  | 214 => write (r64 s .x4) 80
  | 215 => write (r64 s .x4) 88
  | 216 => s.spAligned = true ∧ read s.sp 32 8
  | 217 => s.spAligned = true ∧ read s.sp 496 8
  | 218 => write (r64 s .x1) 16
  | 219 => s.spAligned = true ∧ read s.sp 480 8
  | 220 => s.spAligned = true ∧ read s.sp 488 8
  | 221 => write (r64 s .x4) 0
  | 223 => write (r64 s .x4) 8
  | 224 => s.spAligned = true ∧ read s.sp 104 8
  | 225 => write (r64 s .x4) 16
  | 226 => s.spAligned = true ∧ read s.sp 48 8
  | 227 => write (r64 s .x4) 24
  | 228 => s.spAligned = true ∧ read s.sp 472 8
  | 229 => write (r64 s .x4) 32
  | 230 => s.spAligned = true ∧ read s.sp 80 8
  | 231 => write (r64 s .x4) 40
  | 232 => s.spAligned = true ∧ read s.sp 128 8
  | 233 => write (r64 s .x4) 48
  | 237 => write (r64 s .x6) 0
  | 240 => s.spAligned = true
  | 241 => s.spAligned = true ∧ read s.sp 128 8
  | 242 => s.mem.canRead (r64 s .x4) 1 = true
  | 243 => s.mem.canWrite (r64 s .x5) 1 = true
  | 250 => s.spAligned = true
  | 251 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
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
  | 25 => store s.sp 88 .x6
  | 26 => store s.sp 120 .x6
  | 27 => store s.sp 128 .x6
  | 28 => load .x0 s.sp 16
  | 29 => load .x4 s.sp 56
  | 30 => write .x0 ((r64 s .x0) + (r64 s .x4))
  | 31 => write .x0 ((r64 s .x0) &&& 18446744073709551608)
  | 32 => write .x4 ((r64 s .x4) &&& 7)
  | 33 => store s.sp 144 .x4
  | 34 => load .x5 s.sp 64
  | 35 => store s.sp 152 .x5
  | 36 => write .x1 (s.sp + 144)
  | 37 => (s.writeReg64 .lr next).setPC (base-29872)
  | 38 => load .x4 s.sp 144
  | 39 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 40 => if s.pstate.z then s.setPC (base+304) else s.setPC next
  | 41 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next
  | 42 => if !s.pstate.z then s.setPC (base+996) else s.setPC next
  | 43 => load .x4 s.sp 56
  | 44 => load .x5 s.sp 64
  | 45 => load .x6 s.sp 184
  | 46 => write .x5 ((r64 s .x5) - (r64 s .x6))
  | 47 => store s.sp 64 .x5
  | 48 => write .x6 ((r64 s .x6) + (r64 s .x4))
  | 49 => store s.sp 56 .x6
  | 50 => load .x5 s.sp 152
  | 51 => load .x6 s.sp 160
  | 52 => load .x7 s.sp 168
  | 53 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next
  | 54 => if !s.pstate.z then s.setPC (base+248) else s.setPC next
  | 55 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 56 => if !s.pstate.z then s.setPC (base+112) else s.setPC next
  | 57 => write .x4 ((r64 s .x4) + (r64 s .x7))
  | 58 => store s.sp 120 .x4
  | 59 => load .x7 s.sp 176
  | 60 => store s.sp 128 .x7
  | 61 => s.setPC (base+112)
  | 62 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next
  | 63 => if !s.pstate.z then s.setPC (base+284) else s.setPC next
  | 64 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next
  | 65 => if !s.pstate.z then s.setPC (base+112) else s.setPC next
  | 66 => write .x4 ((r64 s .x4) + (r64 s .x7))
  | 67 => store s.sp 72 .x4
  | 68 => load .x7 s.sp 176
  | 69 => store s.sp 80 .x7
  | 70 => s.setPC (base+112)
  | 71 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 7)).setPC next
  | 72 => if s.pstate.c then s.setPC (base+112) else s.setPC next
  | 73 => write .x7 1
  | 74 => store s.sp 88 .x7
  | 75 => s.setPC (base+112)
  | 76 => load .x6 s.sp 128
  | 77 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 78 => if s.pstate.z then s.setPC (base+996) else s.setPC next
  | 79 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 257)).setPC next
  | 80 => if s.pstate.c then s.setPC (base+996) else s.setPC next
  | 81 => load .x4 s.sp 16
  | 82 => load .x5 s.sp 120
  | 83 => write .x4 ((r64 s .x4) + (r64 s .x5))
  | 84 => write .x5 (s.sp + 208)
  | 85 => store s.sp 192 .x6
  | 86 => write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)
  | 87 => (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next
  | 88 => write .x4 ((r64 s .x4) + 1)
  | 89 => write .x5 ((r64 s .x5) + 1)
  | 90 => write .x6 ((r64 s .x6) - 1)
  | 91 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 92 => if !s.pstate.z then s.setPC (base+344) else s.setPC next
  | 93 => write .x0 (s.sp + 208)
  | 94 => write .x1 (s.sp + 192)
  | 95 => write .x2 (s.sp + 200)
  | 96 => (s.writeReg64 .lr next).setPC (base-112480)
  | 97 => load .x0 s.sp 16
  | 98 => write .x1 (s.sp + 192)
  | 99 => write .x2 (s.sp + 464)
  | 100 => (s.writeReg64 .lr next).setPC (base-65856)
  | 101 => load .x4 s.sp 464
  | 102 => (s.setPState (AddWithCarry64 (r64 s .x4) 1 false).2).setPC next
  | 103 => if s.pstate.z then s.setPC (base+996) else s.setPC next
  | 104 => load .x0 s.sp 16
  | 105 => load .x6 (r64 s .x0) 1344
  | 106 => write .x6 ((r64 s .x6) + (r64 s .x0))
  | 107 => write .x7 456
  | 108 => write .x4 ((r64 s .x4) * (r64 s .x7))
  | 109 => write .x6 ((r64 s .x6) + (r64 s .x4))
  | 110 => load .x7 (r64 s .x6) 8
  | 111 => write .x7 ((r64 s .x7) &&& 1)
  | 112 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next
  | 113 => if s.pstate.z then s.setPC (base+996) else s.setPC next
  | 114 => load .x4 s.sp 88
  | 115 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 116 => if !s.pstate.z then s.setPC (base+484) else s.setPC next
  | 117 => load .x4 s.sp 80
  | 118 => load .x5 (r64 s .x0) 696
  | 119 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x4))).setPC next
  | 120 => if s.pstate.c then s.setPC (base+524) else s.setPC next
  | 121 => load .x1 s.sp 24
  | 122 => load .x4 (r64 s .x1) 0
  | 123 => store s.sp 96 .x4
  | 124 => load .x4 s.sp 464
  | 125 => store s.sp 104 .x4
  | 126 => write .x4 1
  | 127 => store s.sp 112 .x4
  | 128 => write .x1 (s.sp + 96)
  | 129 => (s.writeReg64 .lr next).setPC (base-22832)
  | 130 => s.setPC (base+996)
  | 131 => load .x5 (r64 s .x0) 1424
  | 132 => write .x5 ((r64 s .x5) + (r64 s .x0))
  | 133 => load .x6 (r64 s .x0) 1432
  | 134 => write .x4 0
  | 135 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 136 => if s.pstate.z then s.setPC (base+996) else s.setPC next
  | 137 => load .x7 (r64 s .x5) 0
  | 138 => write .x3 (r64 s .x7)
  | 139 => write .x3 ((r64 s .x3) >>> 32)
  | 140 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 0)).setPC next
  | 141 => if s.pstate.z then s.setPC (base+584) else s.setPC next
  | 142 => write .x5 ((r64 s .x5) + 96)
  | 143 => write .x4 ((r64 s .x4) + 1)
  | 144 => write .x6 ((r64 s .x6) - 1)
  | 145 => s.setPC (base+540)
  | 146 => store s.sp 96 .x5
  | 147 => write .x7 ((r64 s .x7) + 1)
  | 148 => write .x7 ((r64 s .x7) <<< 32)
  | 149 => write .x7 ((r64 s .x7) ||| (r64 s .x4))
  | 150 => store s.sp 104 .x7
  | 151 => load .x1 s.sp 32
  | 152 => load .x4 (r64 s .x1) 0
  | 153 => load .x5 (r64 s .x1) 8
  | 154 => load .x6 (r64 s .x1) 16
  | 155 => write .x5 ((r64 s .x5) + (r64 s .x6))
  | 156 => write .x4 ((r64 s .x4) - (r64 s .x5))
  | 157 => load .x7 s.sp 128
  | 158 => write .x7 ((r64 s .x7) + 63)
  | 159 => write .x7 ((r64 s .x7) &&& 18446744073709551608)
  | 160 => write .x0 1
  | 161 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) (r64 s .x7))).setPC next
  | 162 => if s.pstate.c then s.setPC (base+656) else s.setPC next
  | 163 => s.setPC (base+1000)
  | 164 => write .x5 ((r64 s .x5) + (r64 s .x1))
  | 165 => store s.sp 480 .x5
  | 166 => store s.sp 488 .x7
  | 167 => write .x6 ((r64 s .x6) + (r64 s .x7))
  | 168 => store s.sp 496 .x6
  | 169 => load .x0 s.sp 16
  | 170 => write .x1 (s.sp + 80)
  | 171 => write .x2 (s.sp + 472)
  | 172 => (s.writeReg64 .lr next).setPC (base-15392)
  | 173 => load .x5 s.sp 472
  | 174 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 175 => if s.pstate.z then s.setPC (base+996) else s.setPC next
  | 176 => load .x4 s.sp 16
  | 177 => write .x5 ((r64 s .x5) + (r64 s .x4))
  | 178 => load .x6 s.sp 80
  | 179 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 180 => if s.pstate.z then s.setPC (base+760) else s.setPC next
  | 181 => load .x7 s.sp 72
  | 182 => write .x4 ((r64 s .x4) + (r64 s .x7))
  | 183 => write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)
  | 184 => (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next
  | 185 => write .x4 ((r64 s .x4) + 1)
  | 186 => write .x5 ((r64 s .x5) + 1)
  | 187 => write .x6 ((r64 s .x6) - 1)
  | 188 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 189 => if !s.pstate.z then s.setPC (base+732) else s.setPC next
  | 190 => load .x4 s.sp 96
  | 191 => load .x5 s.sp 104
  | 192 => write .x5 ((r64 s .x5) >>> 32)
  | 193 => write .x6 1
  | 194 => write .x6 ((r64 s .x6) <<< 32)
  | 195 => write .x5 ((r64 s .x5) ||| (r64 s .x6))
  | 196 => store (r64 s .x4) 0 .x5
  | 197 => load .x1 s.sp 24
  | 198 => load .x5 (r64 s .x1) 0
  | 199 => store (r64 s .x4) 8 .x5
  | 200 => load .x5 s.sp 464
  | 201 => store (r64 s .x4) 16 .x5
  | 202 => load .x5 s.sp 472
  | 203 => store (r64 s .x4) 24 .x5
  | 204 => load .x5 s.sp 80
  | 205 => store (r64 s .x4) 32 .x5
  | 206 => load .x1 s.sp 40
  | 207 => load .x5 (r64 s .x1) 0
  | 208 => store (r64 s .x4) 40 .x5
  | 209 => write .x5 0
  | 210 => store (r64 s .x4) 48 .x5
  | 211 => store (r64 s .x4) 56 .x5
  | 212 => store (r64 s .x4) 64 .x5
  | 213 => store (r64 s .x4) 72 .x5
  | 214 => store (r64 s .x4) 80 .x5
  | 215 => store (r64 s .x4) 88 .x5
  | 216 => load .x1 s.sp 32
  | 217 => load .x5 s.sp 496
  | 218 => store (r64 s .x1) 16 .x5
  | 219 => load .x4 s.sp 480
  | 220 => load .x6 s.sp 488
  | 221 => store (r64 s .x4) 0 .x6
  | 222 => write .x5 16
  | 223 => store (r64 s .x4) 8 .x5
  | 224 => load .x5 s.sp 104
  | 225 => store (r64 s .x4) 16 .x5
  | 226 => load .x5 s.sp 48
  | 227 => store (r64 s .x4) 24 .x5
  | 228 => load .x5 s.sp 472
  | 229 => store (r64 s .x4) 32 .x5
  | 230 => load .x5 s.sp 80
  | 231 => store (r64 s .x4) 40 .x5
  | 232 => load .x5 s.sp 128
  | 233 => store (r64 s .x4) 48 .x5
  | 234 => write .x6 ((r64 s .x6) + (r64 s .x4))
  | 235 => write .x5 0
  | 236 => write .x6 ((r64 s .x6) - 8)
  | 237 => store (r64 s .x6) 0 .x5
  | 238 => write .x5 (r64 s .x4)
  | 239 => write .x5 ((r64 s .x5) + 56)
  | 240 => write .x4 (s.sp + 208)
  | 241 => load .x6 s.sp 128
  | 242 => write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)
  | 243 => (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next
  | 244 => write .x4 ((r64 s .x4) + 1)
  | 245 => write .x5 ((r64 s .x5) + 1)
  | 246 => write .x6 ((r64 s .x6) - 1)
  | 247 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next
  | 248 => if !s.pstate.z then s.setPC (base+968) else s.setPC next
  | 249 => write .x0 0
  | 250 => write .sp (s.sp + 624)
  | 251 =>
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 252 => s.setPC (r64 s .lr)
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
    store s.sp 88 .x6) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base 108
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x6) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base 112
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x6) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base 116
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base 120
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base 124
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base 128
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base 132
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) &&& 7)) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base 136
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x4) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base 140
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 64) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base 144
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 152 .x5) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base 148
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 144)) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base 152
    (s.writeReg64 .lr next).setPC (base-29872)) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base 156
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 144) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base 160
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base 164
    if s.pstate.z then s.setPC (base+304) else s.setPC next) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base 168
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base 172
    if !s.pstate.z then s.setPC (base+996) else s.setPC next) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base 176
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 56) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base 180
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 64) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base 184
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 184) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base 188
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) - (r64 s .x6))) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base 192
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 64 .x5) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base 196
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base 200
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 56 .x6) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base 204
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 152) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base 208
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 160) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base 212
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 168) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base 216
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base 220
    if !s.pstate.z then s.setPC (base+248) else s.setPC next) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base 224
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base 228
    if !s.pstate.z then s.setPC (base+112) else s.setPC next) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base 232
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base 236
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 120 .x4) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base 240
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 176) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base 244
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 128 .x7) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    s.setPC (base+112)) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base 252
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base 256
    if !s.pstate.z then s.setPC (base+284) else s.setPC next) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base 260
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 2)).setPC next) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base 264
    if !s.pstate.z then s.setPC (base+112) else s.setPC next) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base 268
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base 272
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 72 .x4) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base 276
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 176) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base 280
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 80 .x7) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    s.setPC (base+112)) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base 288
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 7)).setPC next) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base 292
    if s.pstate.c then s.setPC (base+112) else s.setPC next) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base 296
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 1) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base 300
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 88 .x7) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    s.setPC (base+112)) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base 308
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base 312
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base 316
    if s.pstate.z then s.setPC (base+996) else s.setPC next) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base 320
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 257)).setPC next) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base 324
    if s.pstate.c then s.setPC (base+996) else s.setPC next) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base 328
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 16) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base 332
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 120) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base 336
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x5))) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base 340
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (s.sp + 208)) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base 344
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 192 .x6) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base 348
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base 352
    (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base 356
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base 360
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base 364
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base 368
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base 372
    if !s.pstate.z then s.setPC (base+344) else s.setPC next) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base 376
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (s.sp + 208)) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base 380
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 192)) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base 384
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 200)) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base 388
    (s.writeReg64 .lr next).setPC (base-112480)) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base 392
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base 396
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 192)) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base 400
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 464)) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base 404
    (s.writeReg64 .lr next).setPC (base-65856)) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base 408
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 464) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base 412
    (s.setPState (AddWithCarry64 (r64 s .x4) 1 false).2).setPC next) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base 416
    if s.pstate.z then s.setPC (base+996) else s.setPC next) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base 420
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base 424
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1344) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base 428
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base 432
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 456) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base 436
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) * (r64 s .x7))) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base 440
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base 444
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x6) 8) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base 448
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) &&& 1)) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base 452
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) 0)).setPC next) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base 456
    if s.pstate.z then s.setPC (base+996) else s.setPC next) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base 460
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 88) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base 464
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base 468
    if !s.pstate.z then s.setPC (base+484) else s.setPC next) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base 472
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 80) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base 476
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 696) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base 480
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x4))).setPC next) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base 484
    if s.pstate.c then s.setPC (base+524) else s.setPC next) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base 488
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 24) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base 492
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base 496
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x4) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base 500
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 464) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base 504
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x4) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base 508
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 1) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base 512
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 112 .x4) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base 516
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 96)) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base 520
    (s.writeReg64 .lr next).setPC (base-22832)) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    s.setPC (base+996)) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base 528
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 1424) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base 532
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x0))) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base 536
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x0) 1432) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base 540
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 0) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base 544
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base 548
    if s.pstate.z then s.setPC (base+996) else s.setPC next) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base 552
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x5) 0) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base 556
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (r64 s .x7)) := rfl

@[simp] theorem scalarAt139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base 560
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 ((r64 s .x3) >>> 32)) := rfl

@[simp] theorem scalarAt140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base 564
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 0)).setPC next) := rfl

@[simp] theorem scalarAt141 (base : Word) (s : State) : scalar base s 141 = (
    let next := address base 568
    if s.pstate.z then s.setPC (base+584) else s.setPC next) := rfl

@[simp] theorem scalarAt142 (base : Word) (s : State) : scalar base s 142 = (
    let next := address base 572
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 96)) := rfl

@[simp] theorem scalarAt143 (base : Word) (s : State) : scalar base s 143 = (
    let next := address base 576
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt144 (base : Word) (s : State) : scalar base s 144 = (
    let next := address base 580
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt145 (base : Word) (s : State) : scalar base s 145 = (
    s.setPC (base+540)) := rfl

@[simp] theorem scalarAt146 (base : Word) (s : State) : scalar base s 146 = (
    let next := address base 588
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 96 .x5) := rfl

@[simp] theorem scalarAt147 (base : Word) (s : State) : scalar base s 147 = (
    let next := address base 592
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 1)) := rfl

@[simp] theorem scalarAt148 (base : Word) (s : State) : scalar base s 148 = (
    let next := address base 596
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) <<< 32)) := rfl

@[simp] theorem scalarAt149 (base : Word) (s : State) : scalar base s 149 = (
    let next := address base 600
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) ||| (r64 s .x4))) := rfl

@[simp] theorem scalarAt150 (base : Word) (s : State) : scalar base s 150 = (
    let next := address base 604
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 104 .x7) := rfl

@[simp] theorem scalarAt151 (base : Word) (s : State) : scalar base s 151 = (
    let next := address base 608
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 32) := rfl

@[simp] theorem scalarAt152 (base : Word) (s : State) : scalar base s 152 = (
    let next := address base 612
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base 616
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 8) := rfl

@[simp] theorem scalarAt154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base 620
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 (r64 s .x1) 16) := rfl

@[simp] theorem scalarAt155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base 624
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x6))) := rfl

@[simp] theorem scalarAt156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base 628
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base 632
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 128) := rfl

@[simp] theorem scalarAt158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base 636
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 63)) := rfl

@[simp] theorem scalarAt159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base 640
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base 644
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 1) := rfl

@[simp] theorem scalarAt161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base 648
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) (r64 s .x7))).setPC next) := rfl

@[simp] theorem scalarAt162 (base : Word) (s : State) : scalar base s 162 = (
    let next := address base 652
    if s.pstate.c then s.setPC (base+656) else s.setPC next) := rfl

@[simp] theorem scalarAt163 (base : Word) (s : State) : scalar base s 163 = (
    s.setPC (base+1000)) := rfl

@[simp] theorem scalarAt164 (base : Word) (s : State) : scalar base s 164 = (
    let next := address base 660
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x1))) := rfl

@[simp] theorem scalarAt165 (base : Word) (s : State) : scalar base s 165 = (
    let next := address base 664
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 480 .x5) := rfl

@[simp] theorem scalarAt166 (base : Word) (s : State) : scalar base s 166 = (
    let next := address base 668
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 488 .x7) := rfl

@[simp] theorem scalarAt167 (base : Word) (s : State) : scalar base s 167 = (
    let next := address base 672
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt168 (base : Word) (s : State) : scalar base s 168 = (
    let next := address base 676
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 496 .x6) := rfl

@[simp] theorem scalarAt169 (base : Word) (s : State) : scalar base s 169 = (
    let next := address base 680
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 16) := rfl

@[simp] theorem scalarAt170 (base : Word) (s : State) : scalar base s 170 = (
    let next := address base 684
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 80)) := rfl

@[simp] theorem scalarAt171 (base : Word) (s : State) : scalar base s 171 = (
    let next := address base 688
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 472)) := rfl

@[simp] theorem scalarAt172 (base : Word) (s : State) : scalar base s 172 = (
    let next := address base 692
    (s.writeReg64 .lr next).setPC (base-15392)) := rfl

@[simp] theorem scalarAt173 (base : Word) (s : State) : scalar base s 173 = (
    let next := address base 696
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 472) := rfl

@[simp] theorem scalarAt174 (base : Word) (s : State) : scalar base s 174 = (
    let next := address base 700
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt175 (base : Word) (s : State) : scalar base s 175 = (
    let next := address base 704
    if s.pstate.z then s.setPC (base+996) else s.setPC next) := rfl

@[simp] theorem scalarAt176 (base : Word) (s : State) : scalar base s 176 = (
    let next := address base 708
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 16) := rfl

@[simp] theorem scalarAt177 (base : Word) (s : State) : scalar base s 177 = (
    let next := address base 712
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt178 (base : Word) (s : State) : scalar base s 178 = (
    let next := address base 716
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 80) := rfl

@[simp] theorem scalarAt179 (base : Word) (s : State) : scalar base s 179 = (
    let next := address base 720
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt180 (base : Word) (s : State) : scalar base s 180 = (
    let next := address base 724
    if s.pstate.z then s.setPC (base+760) else s.setPC next) := rfl

@[simp] theorem scalarAt181 (base : Word) (s : State) : scalar base s 181 = (
    let next := address base 728
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 s.sp 72) := rfl

@[simp] theorem scalarAt182 (base : Word) (s : State) : scalar base s 182 = (
    let next := address base 732
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + (r64 s .x7))) := rfl

@[simp] theorem scalarAt183 (base : Word) (s : State) : scalar base s 183 = (
    let next := address base 736
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)) := rfl

@[simp] theorem scalarAt184 (base : Word) (s : State) : scalar base s 184 = (
    let next := address base 740
    (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next) := rfl

@[simp] theorem scalarAt185 (base : Word) (s : State) : scalar base s 185 = (
    let next := address base 744
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt186 (base : Word) (s : State) : scalar base s 186 = (
    let next := address base 748
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt187 (base : Word) (s : State) : scalar base s 187 = (
    let next := address base 752
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt188 (base : Word) (s : State) : scalar base s 188 = (
    let next := address base 756
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt189 (base : Word) (s : State) : scalar base s 189 = (
    let next := address base 760
    if !s.pstate.z then s.setPC (base+732) else s.setPC next) := rfl

@[simp] theorem scalarAt190 (base : Word) (s : State) : scalar base s 190 = (
    let next := address base 764
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 96) := rfl

@[simp] theorem scalarAt191 (base : Word) (s : State) : scalar base s 191 = (
    let next := address base 768
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 104) := rfl

@[simp] theorem scalarAt192 (base : Word) (s : State) : scalar base s 192 = (
    let next := address base 772
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) >>> 32)) := rfl

@[simp] theorem scalarAt193 (base : Word) (s : State) : scalar base s 193 = (
    let next := address base 776
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 1) := rfl

@[simp] theorem scalarAt194 (base : Word) (s : State) : scalar base s 194 = (
    let next := address base 780
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) <<< 32)) := rfl

@[simp] theorem scalarAt195 (base : Word) (s : State) : scalar base s 195 = (
    let next := address base 784
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) ||| (r64 s .x6))) := rfl

@[simp] theorem scalarAt196 (base : Word) (s : State) : scalar base s 196 = (
    let next := address base 788
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 0 .x5) := rfl

@[simp] theorem scalarAt197 (base : Word) (s : State) : scalar base s 197 = (
    let next := address base 792
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 24) := rfl

@[simp] theorem scalarAt198 (base : Word) (s : State) : scalar base s 198 = (
    let next := address base 796
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt199 (base : Word) (s : State) : scalar base s 199 = (
    let next := address base 800
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 8 .x5) := rfl

@[simp] theorem scalarAt200 (base : Word) (s : State) : scalar base s 200 = (
    let next := address base 804
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 464) := rfl

@[simp] theorem scalarAt201 (base : Word) (s : State) : scalar base s 201 = (
    let next := address base 808
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 16 .x5) := rfl

@[simp] theorem scalarAt202 (base : Word) (s : State) : scalar base s 202 = (
    let next := address base 812
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 472) := rfl

@[simp] theorem scalarAt203 (base : Word) (s : State) : scalar base s 203 = (
    let next := address base 816
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 24 .x5) := rfl

@[simp] theorem scalarAt204 (base : Word) (s : State) : scalar base s 204 = (
    let next := address base 820
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 80) := rfl

@[simp] theorem scalarAt205 (base : Word) (s : State) : scalar base s 205 = (
    let next := address base 824
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 32 .x5) := rfl

@[simp] theorem scalarAt206 (base : Word) (s : State) : scalar base s 206 = (
    let next := address base 828
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 40) := rfl

@[simp] theorem scalarAt207 (base : Word) (s : State) : scalar base s 207 = (
    let next := address base 832
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt208 (base : Word) (s : State) : scalar base s 208 = (
    let next := address base 836
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 40 .x5) := rfl

@[simp] theorem scalarAt209 (base : Word) (s : State) : scalar base s 209 = (
    let next := address base 840
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 0) := rfl

@[simp] theorem scalarAt210 (base : Word) (s : State) : scalar base s 210 = (
    let next := address base 844
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 48 .x5) := rfl

@[simp] theorem scalarAt211 (base : Word) (s : State) : scalar base s 211 = (
    let next := address base 848
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 56 .x5) := rfl

@[simp] theorem scalarAt212 (base : Word) (s : State) : scalar base s 212 = (
    let next := address base 852
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 64 .x5) := rfl

@[simp] theorem scalarAt213 (base : Word) (s : State) : scalar base s 213 = (
    let next := address base 856
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 72 .x5) := rfl

@[simp] theorem scalarAt214 (base : Word) (s : State) : scalar base s 214 = (
    let next := address base 860
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 80 .x5) := rfl

@[simp] theorem scalarAt215 (base : Word) (s : State) : scalar base s 215 = (
    let next := address base 864
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 88 .x5) := rfl

@[simp] theorem scalarAt216 (base : Word) (s : State) : scalar base s 216 = (
    let next := address base 868
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 32) := rfl

@[simp] theorem scalarAt217 (base : Word) (s : State) : scalar base s 217 = (
    let next := address base 872
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 496) := rfl

@[simp] theorem scalarAt218 (base : Word) (s : State) : scalar base s 218 = (
    let next := address base 876
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x1) 16 .x5) := rfl

@[simp] theorem scalarAt219 (base : Word) (s : State) : scalar base s 219 = (
    let next := address base 880
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 s.sp 480) := rfl

@[simp] theorem scalarAt220 (base : Word) (s : State) : scalar base s 220 = (
    let next := address base 884
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 488) := rfl

@[simp] theorem scalarAt221 (base : Word) (s : State) : scalar base s 221 = (
    let next := address base 888
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 0 .x6) := rfl

@[simp] theorem scalarAt222 (base : Word) (s : State) : scalar base s 222 = (
    let next := address base 892
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 16) := rfl

@[simp] theorem scalarAt223 (base : Word) (s : State) : scalar base s 223 = (
    let next := address base 896
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 8 .x5) := rfl

@[simp] theorem scalarAt224 (base : Word) (s : State) : scalar base s 224 = (
    let next := address base 900
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 104) := rfl

@[simp] theorem scalarAt225 (base : Word) (s : State) : scalar base s 225 = (
    let next := address base 904
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 16 .x5) := rfl

@[simp] theorem scalarAt226 (base : Word) (s : State) : scalar base s 226 = (
    let next := address base 908
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 48) := rfl

@[simp] theorem scalarAt227 (base : Word) (s : State) : scalar base s 227 = (
    let next := address base 912
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 24 .x5) := rfl

@[simp] theorem scalarAt228 (base : Word) (s : State) : scalar base s 228 = (
    let next := address base 916
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 472) := rfl

@[simp] theorem scalarAt229 (base : Word) (s : State) : scalar base s 229 = (
    let next := address base 920
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 32 .x5) := rfl

@[simp] theorem scalarAt230 (base : Word) (s : State) : scalar base s 230 = (
    let next := address base 924
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 80) := rfl

@[simp] theorem scalarAt231 (base : Word) (s : State) : scalar base s 231 = (
    let next := address base 928
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 40 .x5) := rfl

@[simp] theorem scalarAt232 (base : Word) (s : State) : scalar base s 232 = (
    let next := address base 932
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 s.sp 128) := rfl

@[simp] theorem scalarAt233 (base : Word) (s : State) : scalar base s 233 = (
    let next := address base 936
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x4) 48 .x5) := rfl

@[simp] theorem scalarAt234 (base : Word) (s : State) : scalar base s 234 = (
    let next := address base 940
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) + (r64 s .x4))) := rfl

@[simp] theorem scalarAt235 (base : Word) (s : State) : scalar base s 235 = (
    let next := address base 944
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 0) := rfl

@[simp] theorem scalarAt236 (base : Word) (s : State) : scalar base s 236 = (
    let next := address base 948
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 8)) := rfl

@[simp] theorem scalarAt237 (base : Word) (s : State) : scalar base s 237 = (
    let next := address base 952
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x6) 0 .x5) := rfl

@[simp] theorem scalarAt238 (base : Word) (s : State) : scalar base s 238 = (
    let next := address base 956
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 (r64 s .x4)) := rfl

@[simp] theorem scalarAt239 (base : Word) (s : State) : scalar base s 239 = (
    let next := address base 960
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 56)) := rfl

@[simp] theorem scalarAt240 (base : Word) (s : State) : scalar base s 240 = (
    let next := address base 964
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (s.sp + 208)) := rfl

@[simp] theorem scalarAt241 (base : Word) (s : State) : scalar base s 241 = (
    let next := address base 968
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x6 s.sp 128) := rfl

@[simp] theorem scalarAt242 (base : Word) (s : State) : scalar base s 242 = (
    let next := address base 972
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((s.mem.read8 (r64 s .x4)).setWidth 64)) := rfl

@[simp] theorem scalarAt243 (base : Word) (s : State) : scalar base s 243 = (
    let next := address base 976
    (s.setMem (s.mem.write8 (r64 s .x5) ((r64 s .x7).truncate 8))).setPC next) := rfl

@[simp] theorem scalarAt244 (base : Word) (s : State) : scalar base s 244 = (
    let next := address base 980
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) + 1)) := rfl

@[simp] theorem scalarAt245 (base : Word) (s : State) : scalar base s 245 = (
    let next := address base 984
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) + 1)) := rfl

@[simp] theorem scalarAt246 (base : Word) (s : State) : scalar base s 246 = (
    let next := address base 988
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 1)) := rfl

@[simp] theorem scalarAt247 (base : Word) (s : State) : scalar base s 247 = (
    let next := address base 992
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 0)).setPC next) := rfl

@[simp] theorem scalarAt248 (base : Word) (s : State) : scalar base s 248 = (
    let next := address base 996
    if !s.pstate.z then s.setPC (base+968) else s.setPC next) := rfl

@[simp] theorem scalarAt249 (base : Word) (s : State) : scalar base s 249 = (
    let next := address base 1000
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt250 (base : Word) (s : State) : scalar base s 250 = (
    let next := address base 1004
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .sp (s.sp + 624)) := rfl

@[simp] theorem scalarAt251 (base : Word) (s : State) : scalar base s 251 = (
    let next := address base 1008
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt252 (base : Word) (s : State) : scalar base s 252 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_rpc_msg_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138, scalarAt139, scalarAt140, scalarAt141, scalarAt142, scalarAt143, scalarAt144, scalarAt145, scalarAt146, scalarAt147, scalarAt148, scalarAt149, scalarAt150, scalarAt151, scalarAt152, scalarAt153, scalarAt154, scalarAt155, scalarAt156, scalarAt157, scalarAt158, scalarAt159, scalarAt160, scalarAt161, scalarAt162, scalarAt163, scalarAt164, scalarAt165, scalarAt166, scalarAt167, scalarAt168, scalarAt169, scalarAt170, scalarAt171, scalarAt172, scalarAt173, scalarAt174, scalarAt175, scalarAt176, scalarAt177, scalarAt178, scalarAt179, scalarAt180, scalarAt181, scalarAt182, scalarAt183, scalarAt184, scalarAt185, scalarAt186, scalarAt187, scalarAt188, scalarAt189, scalarAt190, scalarAt191, scalarAt192, scalarAt193, scalarAt194, scalarAt195, scalarAt196, scalarAt197, scalarAt198, scalarAt199, scalarAt200, scalarAt201, scalarAt202, scalarAt203, scalarAt204, scalarAt205, scalarAt206, scalarAt207, scalarAt208, scalarAt209, scalarAt210, scalarAt211, scalarAt212, scalarAt213, scalarAt214, scalarAt215, scalarAt216, scalarAt217, scalarAt218, scalarAt219, scalarAt220, scalarAt221, scalarAt222, scalarAt223, scalarAt224, scalarAt225, scalarAt226, scalarAt227, scalarAt228, scalarAt229, scalarAt230, scalarAt231, scalarAt232, scalarAt233, scalarAt234, scalarAt235, scalarAt236, scalarAt237, scalarAt238, scalarAt239, scalarAt240, scalarAt241, scalarAt242, scalarAt243, scalarAt244, scalarAt245, scalarAt246, scalarAt247, scalarAt248, scalarAt249, scalarAt250, scalarAt251, scalarAt252]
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


end Libp2p.RpcMsg.ARM64
