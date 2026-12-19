import Models.CheckEventARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.CheckEvent.ARM64
open Arm64
set_option maxRecDepth 100000
set_option maxHeartbeats 500000000
set_option linter.unusedSimpArgs false

abbrev r64 := State.readReg64
def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i

def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp - 16) 0 ∧ write (s.sp - 16) 8
  | 1 => s.spAligned = true
  | 2 => read (r64 s .x1) 0 8
  | 5 => read (r64 s .x0) 0 8
  | 13 => read (r64 s .x0) 8 8
  | 31 => read (r64 s .x0) 24 8
  | 54 => read (r64 s .x0) 56 8
  | 57 => read (r64 s .x0) 112 8
  | 62 => read (r64 s .x2) 1520 8
  | 73 => read (r64 s .x0) 32 8
  | 82 => read (r64 s .x7) 0 8
  | 88 => s.mem.canRead ((r64 s .x1)) 1 = true
  | 105 => read (r64 s .x0) 24 8
  | 118 => read (r64 s .x0) 16 8
  | 129 => read (r64 s .x0) 16 8
  | 142 => read (r64 s .x0) 16 8
  | 147 => read (r64 s .x0) 56 8
  | 157 => read (r64 s .x2) 696 8
  | 158 => read (r64 s .x0) 64 8
  | 168 => read (r64 s .x0) 24 8
  | 178 => read (r64 s .x0) 24 8
  | 193 => read (r64 s .x0) 16 8
  | 206 => read (r64 s .x0) 16 8
  | 211 => read (r64 s .x2) 1216 8
  | 214 => read (r64 s .x0) 24 8
  | 225 => read (r64 s .x0) 16 8
  | 238 => read (r64 s .x0) 24 8
  | 246 => read (r64 s .x2) 688 8
  | 249 => read (r64 s .x0) 32 8
  | 256 => read (r64 s .x0) 40 8
  | 263 => read (r64 s .x0) 48 8
  | 273 => read (r64 s .x0) 24 8
  | 278 => read (r64 s .x0) 32 8
  | 291 => read (r64 s .x2) 1520 8
  | 298 => read (r64 s .x0) 56 8
  | 312 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
    (address b (o+8)) (r64 s t)
  let f := s.sp - 16
  match i with
  | 0 => ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => load .x5 (r64 s .x1) 0
  | 3 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 16)).setPC next
  | 4 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 5 => load .x3 (r64 s .x0) 0
  | 6 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x3))).setPC next
  | 7 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 8 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 24)).setPC next
  | 9 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 10 => write .x5 ((r64 s .x3) &&& 7)
  | 11 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 12 => if !s.pstate.z then s.setPC (base+1224) else s.setPC next
  | 13 => load .x4 (r64 s .x0) 8
  | 14 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next
  | 15 => if !s.pstate.z then s.setPC (base+76) else s.setPC next
  | 16 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 56)).setPC next
  | 17 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 18 => s.setPC (base+1240)
  | 19 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 2)).setPC next
  | 20 => if !s.pstate.z then s.setPC (base+88) else s.setPC next
  | 21 => s.setPC (base+1232)
  | 22 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 3)).setPC next
  | 23 => if !s.pstate.z then s.setPC (base+108) else s.setPC next
  | 24 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 25 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 26 => s.setPC (base+1232)
  | 27 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 4)).setPC next
  | 28 => if !s.pstate.z then s.setPC (base+160) else s.setPC next
  | 29 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 30 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 31 => load .x5 (r64 s .x0) 24
  | 32 => write .x9 65536
  | 33 => write .x9 ((r64 s .x9) + 1)
  | 34 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x9))).setPC next
  | 35 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 36 => write .x6 ((r64 s .x3) - 32)
  | 37 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 38 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 39 => s.setPC (base+1232)
  | 40 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 5)).setPC next
  | 41 => if !s.pstate.z then s.setPC (base+180) else s.setPC next
  | 42 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 43 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 44 => s.setPC (base+1232)
  | 45 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 6)).setPC next
  | 46 => if !s.pstate.z then s.setPC (base+200) else s.setPC next
  | 47 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 48 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 49 => s.setPC (base+1232)
  | 50 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 7)).setPC next
  | 51 => if !s.pstate.z then s.setPC (base+264) else s.setPC next
  | 52 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 128)).setPC next
  | 53 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 54 => load .x5 (r64 s .x0) 56
  | 55 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 49)).setPC next
  | 56 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 57 => load .x5 (r64 s .x0) 112
  | 58 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next
  | 59 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 60 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 61 => if s.pstate.z then s.setPC (base+260) else s.setPC next
  | 62 => load .x5 (r64 s .x2) 1520
  | 63 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 64 => if s.pstate.z then s.setPC (base+1224) else s.setPC next
  | 65 => s.setPC (base+1240)
  | 66 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 8)).setPC next
  | 67 => if !s.pstate.z then s.setPC (base+276) else s.setPC next
  | 68 => s.setPC (base+1232)
  | 69 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 9)).setPC next
  | 70 => if !s.pstate.z then s.setPC (base+404) else s.setPC next
  | 71 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 40)).setPC next
  | 72 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 73 => load .x5 (r64 s .x0) 32
  | 74 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 75 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 76 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 5)).setPC next
  | 77 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 78 => write .x7 ((r64 s .x0) + 40)
  | 79 => write .x6 ((r64 s .x3) - 40)
  | 80 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 136)).setPC next
  | 81 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 82 => load .x4 (r64 s .x7) 0
  | 83 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next
  | 84 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 85 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 129)).setPC next
  | 86 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 87 => write .x1 ((r64 s .x7) + 8)
  | 88 => write .x2 ((s.mem.read8 ((r64 s .x1))).setWidth 64)
  | 89 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x2) 10)).setPC next
  | 90 => if s.pstate.z then s.setPC (base+1224) else s.setPC next
  | 91 => write .x1 ((r64 s .x1) + 1)
  | 92 => write .x4 ((r64 s .x4) - 1)
  | 93 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next
  | 94 => if !s.pstate.z then s.setPC (base+352) else s.setPC next
  | 95 => write .x7 ((r64 s .x7) + 136)
  | 96 => write .x6 ((r64 s .x6) - 136)
  | 97 => write .x5 ((r64 s .x5) - 1)
  | 98 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 99 => if !s.pstate.z then s.setPC (base+320) else s.setPC next
  | 100 => s.setPC (base+1232)
  | 101 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 10)).setPC next
  | 102 => if !s.pstate.z then s.setPC (base+440) else s.setPC next
  | 103 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 104 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 105 => load .x5 (r64 s .x0) 24
  | 106 => write .x6 ((r64 s .x3) - 32)
  | 107 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 108 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 109 => s.setPC (base+1232)
  | 110 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 11)).setPC next
  | 111 => if !s.pstate.z then s.setPC (base+452) else s.setPC next
  | 112 => s.setPC (base+1232)
  | 113 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 12)).setPC next
  | 114 => if !s.pstate.z then s.setPC (base+464) else s.setPC next
  | 115 => s.setPC (base+1232)
  | 116 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 13)).setPC next
  | 117 => if !s.pstate.z then s.setPC (base+508) else s.setPC next
  | 118 => load .x5 (r64 s .x0) 16
  | 119 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 120 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 121 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 122 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 123 => write .x6 ((r64 s .x3) - 24)
  | 124 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 125 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 126 => s.setPC (base+1232)
  | 127 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 14)).setPC next
  | 128 => if !s.pstate.z then s.setPC (base+552) else s.setPC next
  | 129 => load .x5 (r64 s .x0) 16
  | 130 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 131 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 132 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 133 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 134 => write .x6 ((r64 s .x3) - 24)
  | 135 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 136 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 137 => s.setPC (base+1232)
  | 138 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 15)).setPC next
  | 139 => if !s.pstate.z then s.setPC (base+656) else s.setPC next
  | 140 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 72)).setPC next
  | 141 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 142 => load .x5 (r64 s .x0) 16
  | 143 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 144 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 145 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 33)).setPC next
  | 146 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 147 => load .x5 (r64 s .x0) 56
  | 148 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 149 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 150 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 151 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 152 => write .x6 ((r64 s .x3) - 72)
  | 153 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 154 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 155 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 156 => write .x6 ((r64 s .x6) &&& 18446744073709551608)
  | 157 => load .x7 (r64 s .x2) 696
  | 158 => load .x5 (r64 s .x0) 64
  | 159 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next
  | 160 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 161 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 162 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 163 => s.setPC (base+1232)
  | 164 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 16)).setPC next
  | 165 => if !s.pstate.z then s.setPC (base+696) else s.setPC next
  | 166 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 64)).setPC next
  | 167 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 168 => load .x5 (r64 s .x0) 24
  | 169 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 170 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 171 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 33)).setPC next
  | 172 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 173 => s.setPC (base+1232)
  | 174 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 17)).setPC next
  | 175 => if !s.pstate.z then s.setPC (base+736) else s.setPC next
  | 176 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 177 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 178 => load .x5 (r64 s .x0) 24
  | 179 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 180 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 181 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next
  | 182 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 183 => s.setPC (base+1232)
  | 184 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 18)).setPC next
  | 185 => if !s.pstate.z then s.setPC (base+756) else s.setPC next
  | 186 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 187 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 188 => s.setPC (base+1232)
  | 189 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 19)).setPC next
  | 190 => if !s.pstate.z then s.setPC (base+808) else s.setPC next
  | 191 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 160)).setPC next
  | 192 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 193 => load .x5 (r64 s .x0) 16
  | 194 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 195 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 196 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 197 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 198 => write .x6 ((r64 s .x3) - 160)
  | 199 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 200 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 201 => s.setPC (base+1232)
  | 202 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 20)).setPC next
  | 203 => if !s.pstate.z then s.setPC (base+892) else s.setPC next
  | 204 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next
  | 205 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 206 => load .x5 (r64 s .x0) 16
  | 207 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next
  | 208 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 209 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 210 => if s.pstate.z then s.setPC (base+856) else s.setPC next
  | 211 => load .x5 (r64 s .x2) 1216
  | 212 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 213 => if s.pstate.z then s.setPC (base+1224) else s.setPC next
  | 214 => load .x5 (r64 s .x0) 24
  | 215 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 216 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 217 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 218 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 219 => write .x6 ((r64 s .x3) - 32)
  | 220 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 221 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 222 => s.setPC (base+1232)
  | 223 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 21)).setPC next
  | 224 => if !s.pstate.z then s.setPC (base+936) else s.setPC next
  | 225 => load .x5 (r64 s .x0) 16
  | 226 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 227 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 228 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 229 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 230 => write .x6 ((r64 s .x3) - 24)
  | 231 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 232 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 233 => s.setPC (base+1232)
  | 234 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 22)).setPC next
  | 235 => if !s.pstate.z then s.setPC (base+1076) else s.setPC next
  | 236 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 56)).setPC next
  | 237 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 238 => load .x5 (r64 s .x0) 24
  | 239 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 240 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 241 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 242 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 243 => write .x6 ((r64 s .x3) - 56)
  | 244 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 245 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 246 => load .x7 (r64 s .x2) 688
  | 247 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 248 => write .x6 ((r64 s .x6) &&& 18446744073709551608)
  | 249 => load .x5 (r64 s .x0) 32
  | 250 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next
  | 251 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 252 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 253 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 254 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 255 => write .x6 ((r64 s .x6) &&& 18446744073709551608)
  | 256 => load .x5 (r64 s .x0) 40
  | 257 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next
  | 258 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 259 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 260 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 261 => write .x6 ((r64 s .x6) - (r64 s .x5))
  | 262 => write .x6 ((r64 s .x6) &&& 18446744073709551608)
  | 263 => load .x5 (r64 s .x0) 48
  | 264 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next
  | 265 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 266 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 267 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 268 => s.setPC (base+1232)
  | 269 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 23)).setPC next
  | 270 => if !s.pstate.z then s.setPC (base+1148) else s.setPC next
  | 271 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 40)).setPC next
  | 272 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 273 => load .x5 (r64 s .x0) 24
  | 274 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 275 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 276 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next
  | 277 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 278 => load .x5 (r64 s .x0) 32
  | 279 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next
  | 280 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 281 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next
  | 282 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 283 => write .x6 ((r64 s .x3) - 40)
  | 284 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 285 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 286 => s.setPC (base+1232)
  | 287 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 24)).setPC next
  | 288 => if !s.pstate.z then s.setPC (base+1224) else s.setPC next
  | 289 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 64)).setPC next
  | 290 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 291 => load .x5 (r64 s .x2) 1520
  | 292 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next
  | 293 => if s.pstate.z then s.setPC (base+1224) else s.setPC next
  | 294 => write .x9 65536
  | 295 => write .x9 ((r64 s .x9) + 65)
  | 296 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) (r64 s .x9))).setPC next
  | 297 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 298 => load .x5 (r64 s .x0) 56
  | 299 => write .x9 65536
  | 300 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x9))).setPC next
  | 301 => if s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 302 => write .x6 ((r64 s .x3) - 64)
  | 303 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next
  | 304 => if !s.pstate.c then s.setPC (base+1224) else s.setPC next
  | 305 => s.setPC (base+1240)
  | 306 => write .x0 2
  | 307 => s.setPC (base+1248)
  | 308 => write .x0 0
  | 309 => s.setPC (base+1248)
  | 310 => write .x0 ((r64 s .x0) + 24)
  | 311 => (s.writeReg64 .lr next).setPC (base+1264)
  | 312 =>
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 313 => s.setPC (r64 s .lr)
  | _ => s


@[simp] theorem scalarAt0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base (4)
    let pair := fun b o r t => (s.mem.write64 (address b o) (r64 s r)).write64
      (address b (o+8)) (r64 s t)
    let f := s.sp - 16
    ((s.setMem (pair f 0 (.gpr 29) .lr)).writeReg64 .sp f).setPC next) := rfl

@[simp] theorem scalarAt1 (base : Word) (s : State) : scalar base s 1 = (
    let next := address base (8)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write (.gpr 29) s.sp) := rfl

@[simp] theorem scalarAt2 (base : Word) (s : State) : scalar base s 2 = (
    let next := address base (12)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x1) 0) := rfl

@[simp] theorem scalarAt3 (base : Word) (s : State) : scalar base s 3 = (
    let next := address base (16)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 16)).setPC next) := rfl

@[simp] theorem scalarAt4 (base : Word) (s : State) : scalar base s 4 = (
    let next := address base (20)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt5 (base : Word) (s : State) : scalar base s 5 = (
    let next := address base (24)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x0) 0) := rfl

@[simp] theorem scalarAt6 (base : Word) (s : State) : scalar base s 6 = (
    let next := address base (28)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x3))).setPC next) := rfl

@[simp] theorem scalarAt7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base (32)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base (36)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 24)).setPC next) := rfl

@[simp] theorem scalarAt9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base (40)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base (44)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x3) &&& 7)) := rfl

@[simp] theorem scalarAt11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base (48)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base (52)
    if !s.pstate.z then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base (56)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x0) 8) := rfl

@[simp] theorem scalarAt14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base (60)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next) := rfl

@[simp] theorem scalarAt15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base (64)
    if !s.pstate.z then s.setPC (base+76) else s.setPC next) := rfl

@[simp] theorem scalarAt16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base (68)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 56)).setPC next) := rfl

@[simp] theorem scalarAt17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base (72)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt18 (base : Word) (s : State) : scalar base s 18 = (
    s.setPC (base+1240)) := rfl

@[simp] theorem scalarAt19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base (80)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 2)).setPC next) := rfl

@[simp] theorem scalarAt20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base (84)
    if !s.pstate.z then s.setPC (base+88) else s.setPC next) := rfl

@[simp] theorem scalarAt21 (base : Word) (s : State) : scalar base s 21 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base (92)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 3)).setPC next) := rfl

@[simp] theorem scalarAt23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base (96)
    if !s.pstate.z then s.setPC (base+108) else s.setPC next) := rfl

@[simp] theorem scalarAt24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base (100)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base (104)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt26 (base : Word) (s : State) : scalar base s 26 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base (112)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 4)).setPC next) := rfl

@[simp] theorem scalarAt28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base (116)
    if !s.pstate.z then s.setPC (base+160) else s.setPC next) := rfl

@[simp] theorem scalarAt29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base (120)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base (124)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base (128)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 24) := rfl

@[simp] theorem scalarAt32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base (132)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 65536) := rfl

@[simp] theorem scalarAt33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base (136)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 ((r64 s .x9) + 1)) := rfl

@[simp] theorem scalarAt34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base (140)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x9))).setPC next) := rfl

@[simp] theorem scalarAt35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base (144)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base (148)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 32)) := rfl

@[simp] theorem scalarAt37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base (152)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base (156)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt39 (base : Word) (s : State) : scalar base s 39 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base (164)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 5)).setPC next) := rfl

@[simp] theorem scalarAt41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base (168)
    if !s.pstate.z then s.setPC (base+180) else s.setPC next) := rfl

@[simp] theorem scalarAt42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base (172)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt43 (base : Word) (s : State) : scalar base s 43 = (
    let next := address base (176)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt44 (base : Word) (s : State) : scalar base s 44 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base (184)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 6)).setPC next) := rfl

@[simp] theorem scalarAt46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base (188)
    if !s.pstate.z then s.setPC (base+200) else s.setPC next) := rfl

@[simp] theorem scalarAt47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base (192)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base (196)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt49 (base : Word) (s : State) : scalar base s 49 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base (204)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 7)).setPC next) := rfl

@[simp] theorem scalarAt51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base (208)
    if !s.pstate.z then s.setPC (base+264) else s.setPC next) := rfl

@[simp] theorem scalarAt52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base (212)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 128)).setPC next) := rfl

@[simp] theorem scalarAt53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base (216)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base (220)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 56) := rfl

@[simp] theorem scalarAt55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base (224)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 49)).setPC next) := rfl

@[simp] theorem scalarAt56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base (228)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base (232)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 112) := rfl

@[simp] theorem scalarAt58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base (236)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 2)).setPC next) := rfl

@[simp] theorem scalarAt59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base (240)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base (244)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base (248)
    if s.pstate.z then s.setPC (base+260) else s.setPC next) := rfl

@[simp] theorem scalarAt62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base (252)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x2) 1520) := rfl

@[simp] theorem scalarAt63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base (256)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base (260)
    if s.pstate.z then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt65 (base : Word) (s : State) : scalar base s 65 = (
    s.setPC (base+1240)) := rfl

@[simp] theorem scalarAt66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base (268)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 8)).setPC next) := rfl

@[simp] theorem scalarAt67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base (272)
    if !s.pstate.z then s.setPC (base+276) else s.setPC next) := rfl

@[simp] theorem scalarAt68 (base : Word) (s : State) : scalar base s 68 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base (280)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 9)).setPC next) := rfl

@[simp] theorem scalarAt70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base (284)
    if !s.pstate.z then s.setPC (base+404) else s.setPC next) := rfl

@[simp] theorem scalarAt71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base (288)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 40)).setPC next) := rfl

@[simp] theorem scalarAt72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base (292)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base (296)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 32) := rfl

@[simp] theorem scalarAt74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base (300)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base (304)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base (308)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 5)).setPC next) := rfl

@[simp] theorem scalarAt77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base (312)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base (316)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x0) + 40)) := rfl

@[simp] theorem scalarAt79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base (320)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 40)) := rfl

@[simp] theorem scalarAt80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base (324)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) 136)).setPC next) := rfl

@[simp] theorem scalarAt81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base (328)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base (332)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x4 (r64 s .x7) 0) := rfl

@[simp] theorem scalarAt83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base (336)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 1)).setPC next) := rfl

@[simp] theorem scalarAt84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base (340)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base (344)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 129)).setPC next) := rfl

@[simp] theorem scalarAt86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base (348)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base (352)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 ((r64 s .x7) + 8)) := rfl

@[simp] theorem scalarAt88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base (356)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 ((s.mem.read8 ((r64 s .x1))).setWidth 64)) := rfl

@[simp] theorem scalarAt89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base (360)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x2) 10)).setPC next) := rfl

@[simp] theorem scalarAt90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base (364)
    if s.pstate.z then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base (368)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 ((r64 s .x1) + 1)) := rfl

@[simp] theorem scalarAt92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base (372)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 ((r64 s .x4) - 1)) := rfl

@[simp] theorem scalarAt93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base (376)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 0)).setPC next) := rfl

@[simp] theorem scalarAt94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base (380)
    if !s.pstate.z then s.setPC (base+352) else s.setPC next) := rfl

@[simp] theorem scalarAt95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base (384)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x7 ((r64 s .x7) + 136)) := rfl

@[simp] theorem scalarAt96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base (388)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - 136)) := rfl

@[simp] theorem scalarAt97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base (392)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x5 ((r64 s .x5) - 1)) := rfl

@[simp] theorem scalarAt98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base (396)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base (400)
    if !s.pstate.z then s.setPC (base+320) else s.setPC next) := rfl

@[simp] theorem scalarAt100 (base : Word) (s : State) : scalar base s 100 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base (408)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 10)).setPC next) := rfl

@[simp] theorem scalarAt102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base (412)
    if !s.pstate.z then s.setPC (base+440) else s.setPC next) := rfl

@[simp] theorem scalarAt103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base (416)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base (420)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base (424)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 24) := rfl

@[simp] theorem scalarAt106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base (428)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 32)) := rfl

@[simp] theorem scalarAt107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base (432)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base (436)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt109 (base : Word) (s : State) : scalar base s 109 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base (444)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 11)).setPC next) := rfl

@[simp] theorem scalarAt111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base (448)
    if !s.pstate.z then s.setPC (base+452) else s.setPC next) := rfl

@[simp] theorem scalarAt112 (base : Word) (s : State) : scalar base s 112 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base (456)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 12)).setPC next) := rfl

@[simp] theorem scalarAt114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base (460)
    if !s.pstate.z then s.setPC (base+464) else s.setPC next) := rfl

@[simp] theorem scalarAt115 (base : Word) (s : State) : scalar base s 115 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base (468)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 13)).setPC next) := rfl

@[simp] theorem scalarAt117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base (472)
    if !s.pstate.z then s.setPC (base+508) else s.setPC next) := rfl

@[simp] theorem scalarAt118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base (476)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 16) := rfl

@[simp] theorem scalarAt119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base (480)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base (484)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base (488)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base (492)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base (496)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 24)) := rfl

@[simp] theorem scalarAt124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base (500)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base (504)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt126 (base : Word) (s : State) : scalar base s 126 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base (512)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 14)).setPC next) := rfl

@[simp] theorem scalarAt128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base (516)
    if !s.pstate.z then s.setPC (base+552) else s.setPC next) := rfl

@[simp] theorem scalarAt129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base (520)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 16) := rfl

@[simp] theorem scalarAt130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base (524)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base (528)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base (532)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base (536)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base (540)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 24)) := rfl

@[simp] theorem scalarAt135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base (544)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base (548)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt137 (base : Word) (s : State) : scalar base s 137 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base (556)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 15)).setPC next) := rfl

@[simp] theorem scalarAt139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base (560)
    if !s.pstate.z then s.setPC (base+656) else s.setPC next) := rfl

@[simp] theorem scalarAt140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base (564)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 72)).setPC next) := rfl

@[simp] theorem scalarAt141 (base : Word) (s : State) : scalar base s 141 = (
    let next := address base (568)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt142 (base : Word) (s : State) : scalar base s 142 = (
    let next := address base (572)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 16) := rfl

@[simp] theorem scalarAt143 (base : Word) (s : State) : scalar base s 143 = (
    let next := address base (576)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt144 (base : Word) (s : State) : scalar base s 144 = (
    let next := address base (580)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt145 (base : Word) (s : State) : scalar base s 145 = (
    let next := address base (584)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 33)).setPC next) := rfl

@[simp] theorem scalarAt146 (base : Word) (s : State) : scalar base s 146 = (
    let next := address base (588)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt147 (base : Word) (s : State) : scalar base s 147 = (
    let next := address base (592)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 56) := rfl

@[simp] theorem scalarAt148 (base : Word) (s : State) : scalar base s 148 = (
    let next := address base (596)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt149 (base : Word) (s : State) : scalar base s 149 = (
    let next := address base (600)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt150 (base : Word) (s : State) : scalar base s 150 = (
    let next := address base (604)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt151 (base : Word) (s : State) : scalar base s 151 = (
    let next := address base (608)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt152 (base : Word) (s : State) : scalar base s 152 = (
    let next := address base (612)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 72)) := rfl

@[simp] theorem scalarAt153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base (616)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base (620)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base (624)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base (628)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base (632)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x2) 696) := rfl

@[simp] theorem scalarAt158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base (636)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 64) := rfl

@[simp] theorem scalarAt159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base (640)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base (644)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base (648)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt162 (base : Word) (s : State) : scalar base s 162 = (
    let next := address base (652)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt163 (base : Word) (s : State) : scalar base s 163 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt164 (base : Word) (s : State) : scalar base s 164 = (
    let next := address base (660)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 16)).setPC next) := rfl

@[simp] theorem scalarAt165 (base : Word) (s : State) : scalar base s 165 = (
    let next := address base (664)
    if !s.pstate.z then s.setPC (base+696) else s.setPC next) := rfl

@[simp] theorem scalarAt166 (base : Word) (s : State) : scalar base s 166 = (
    let next := address base (668)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 64)).setPC next) := rfl

@[simp] theorem scalarAt167 (base : Word) (s : State) : scalar base s 167 = (
    let next := address base (672)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt168 (base : Word) (s : State) : scalar base s 168 = (
    let next := address base (676)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 24) := rfl

@[simp] theorem scalarAt169 (base : Word) (s : State) : scalar base s 169 = (
    let next := address base (680)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt170 (base : Word) (s : State) : scalar base s 170 = (
    let next := address base (684)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt171 (base : Word) (s : State) : scalar base s 171 = (
    let next := address base (688)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 33)).setPC next) := rfl

@[simp] theorem scalarAt172 (base : Word) (s : State) : scalar base s 172 = (
    let next := address base (692)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt173 (base : Word) (s : State) : scalar base s 173 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt174 (base : Word) (s : State) : scalar base s 174 = (
    let next := address base (700)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 17)).setPC next) := rfl

@[simp] theorem scalarAt175 (base : Word) (s : State) : scalar base s 175 = (
    let next := address base (704)
    if !s.pstate.z then s.setPC (base+736) else s.setPC next) := rfl

@[simp] theorem scalarAt176 (base : Word) (s : State) : scalar base s 176 = (
    let next := address base (708)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt177 (base : Word) (s : State) : scalar base s 177 = (
    let next := address base (712)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt178 (base : Word) (s : State) : scalar base s 178 = (
    let next := address base (716)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 24) := rfl

@[simp] theorem scalarAt179 (base : Word) (s : State) : scalar base s 179 = (
    let next := address base (720)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt180 (base : Word) (s : State) : scalar base s 180 = (
    let next := address base (724)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt181 (base : Word) (s : State) : scalar base s 181 = (
    let next := address base (728)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next) := rfl

@[simp] theorem scalarAt182 (base : Word) (s : State) : scalar base s 182 = (
    let next := address base (732)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt183 (base : Word) (s : State) : scalar base s 183 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt184 (base : Word) (s : State) : scalar base s 184 = (
    let next := address base (740)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 18)).setPC next) := rfl

@[simp] theorem scalarAt185 (base : Word) (s : State) : scalar base s 185 = (
    let next := address base (744)
    if !s.pstate.z then s.setPC (base+756) else s.setPC next) := rfl

@[simp] theorem scalarAt186 (base : Word) (s : State) : scalar base s 186 = (
    let next := address base (748)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt187 (base : Word) (s : State) : scalar base s 187 = (
    let next := address base (752)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt188 (base : Word) (s : State) : scalar base s 188 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt189 (base : Word) (s : State) : scalar base s 189 = (
    let next := address base (760)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 19)).setPC next) := rfl

@[simp] theorem scalarAt190 (base : Word) (s : State) : scalar base s 190 = (
    let next := address base (764)
    if !s.pstate.z then s.setPC (base+808) else s.setPC next) := rfl

@[simp] theorem scalarAt191 (base : Word) (s : State) : scalar base s 191 = (
    let next := address base (768)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 160)).setPC next) := rfl

@[simp] theorem scalarAt192 (base : Word) (s : State) : scalar base s 192 = (
    let next := address base (772)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt193 (base : Word) (s : State) : scalar base s 193 = (
    let next := address base (776)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 16) := rfl

@[simp] theorem scalarAt194 (base : Word) (s : State) : scalar base s 194 = (
    let next := address base (780)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt195 (base : Word) (s : State) : scalar base s 195 = (
    let next := address base (784)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt196 (base : Word) (s : State) : scalar base s 196 = (
    let next := address base (788)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt197 (base : Word) (s : State) : scalar base s 197 = (
    let next := address base (792)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt198 (base : Word) (s : State) : scalar base s 198 = (
    let next := address base (796)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 160)) := rfl

@[simp] theorem scalarAt199 (base : Word) (s : State) : scalar base s 199 = (
    let next := address base (800)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt200 (base : Word) (s : State) : scalar base s 200 = (
    let next := address base (804)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt201 (base : Word) (s : State) : scalar base s 201 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt202 (base : Word) (s : State) : scalar base s 202 = (
    let next := address base (812)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 20)).setPC next) := rfl

@[simp] theorem scalarAt203 (base : Word) (s : State) : scalar base s 203 = (
    let next := address base (816)
    if !s.pstate.z then s.setPC (base+892) else s.setPC next) := rfl

@[simp] theorem scalarAt204 (base : Word) (s : State) : scalar base s 204 = (
    let next := address base (820)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 32)).setPC next) := rfl

@[simp] theorem scalarAt205 (base : Word) (s : State) : scalar base s 205 = (
    let next := address base (824)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt206 (base : Word) (s : State) : scalar base s 206 = (
    let next := address base (828)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 16) := rfl

@[simp] theorem scalarAt207 (base : Word) (s : State) : scalar base s 207 = (
    let next := address base (832)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 4)).setPC next) := rfl

@[simp] theorem scalarAt208 (base : Word) (s : State) : scalar base s 208 = (
    let next := address base (836)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt209 (base : Word) (s : State) : scalar base s 209 = (
    let next := address base (840)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt210 (base : Word) (s : State) : scalar base s 210 = (
    let next := address base (844)
    if s.pstate.z then s.setPC (base+856) else s.setPC next) := rfl

@[simp] theorem scalarAt211 (base : Word) (s : State) : scalar base s 211 = (
    let next := address base (848)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x2) 1216) := rfl

@[simp] theorem scalarAt212 (base : Word) (s : State) : scalar base s 212 = (
    let next := address base (852)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt213 (base : Word) (s : State) : scalar base s 213 = (
    let next := address base (856)
    if s.pstate.z then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt214 (base : Word) (s : State) : scalar base s 214 = (
    let next := address base (860)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 24) := rfl

@[simp] theorem scalarAt215 (base : Word) (s : State) : scalar base s 215 = (
    let next := address base (864)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt216 (base : Word) (s : State) : scalar base s 216 = (
    let next := address base (868)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt217 (base : Word) (s : State) : scalar base s 217 = (
    let next := address base (872)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt218 (base : Word) (s : State) : scalar base s 218 = (
    let next := address base (876)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt219 (base : Word) (s : State) : scalar base s 219 = (
    let next := address base (880)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 32)) := rfl

@[simp] theorem scalarAt220 (base : Word) (s : State) : scalar base s 220 = (
    let next := address base (884)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt221 (base : Word) (s : State) : scalar base s 221 = (
    let next := address base (888)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt222 (base : Word) (s : State) : scalar base s 222 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt223 (base : Word) (s : State) : scalar base s 223 = (
    let next := address base (896)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 21)).setPC next) := rfl

@[simp] theorem scalarAt224 (base : Word) (s : State) : scalar base s 224 = (
    let next := address base (900)
    if !s.pstate.z then s.setPC (base+936) else s.setPC next) := rfl

@[simp] theorem scalarAt225 (base : Word) (s : State) : scalar base s 225 = (
    let next := address base (904)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 16) := rfl

@[simp] theorem scalarAt226 (base : Word) (s : State) : scalar base s 226 = (
    let next := address base (908)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt227 (base : Word) (s : State) : scalar base s 227 = (
    let next := address base (912)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt228 (base : Word) (s : State) : scalar base s 228 = (
    let next := address base (916)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt229 (base : Word) (s : State) : scalar base s 229 = (
    let next := address base (920)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt230 (base : Word) (s : State) : scalar base s 230 = (
    let next := address base (924)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 24)) := rfl

@[simp] theorem scalarAt231 (base : Word) (s : State) : scalar base s 231 = (
    let next := address base (928)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt232 (base : Word) (s : State) : scalar base s 232 = (
    let next := address base (932)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt233 (base : Word) (s : State) : scalar base s 233 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt234 (base : Word) (s : State) : scalar base s 234 = (
    let next := address base (940)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 22)).setPC next) := rfl

@[simp] theorem scalarAt235 (base : Word) (s : State) : scalar base s 235 = (
    let next := address base (944)
    if !s.pstate.z then s.setPC (base+1076) else s.setPC next) := rfl

@[simp] theorem scalarAt236 (base : Word) (s : State) : scalar base s 236 = (
    let next := address base (948)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 56)).setPC next) := rfl

@[simp] theorem scalarAt237 (base : Word) (s : State) : scalar base s 237 = (
    let next := address base (952)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt238 (base : Word) (s : State) : scalar base s 238 = (
    let next := address base (956)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 24) := rfl

@[simp] theorem scalarAt239 (base : Word) (s : State) : scalar base s 239 = (
    let next := address base (960)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt240 (base : Word) (s : State) : scalar base s 240 = (
    let next := address base (964)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt241 (base : Word) (s : State) : scalar base s 241 = (
    let next := address base (968)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt242 (base : Word) (s : State) : scalar base s 242 = (
    let next := address base (972)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt243 (base : Word) (s : State) : scalar base s 243 = (
    let next := address base (976)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 56)) := rfl

@[simp] theorem scalarAt244 (base : Word) (s : State) : scalar base s 244 = (
    let next := address base (980)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt245 (base : Word) (s : State) : scalar base s 245 = (
    let next := address base (984)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt246 (base : Word) (s : State) : scalar base s 246 = (
    let next := address base (988)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x7 (r64 s .x2) 688) := rfl

@[simp] theorem scalarAt247 (base : Word) (s : State) : scalar base s 247 = (
    let next := address base (992)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt248 (base : Word) (s : State) : scalar base s 248 = (
    let next := address base (996)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt249 (base : Word) (s : State) : scalar base s 249 = (
    let next := address base (1000)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 32) := rfl

@[simp] theorem scalarAt250 (base : Word) (s : State) : scalar base s 250 = (
    let next := address base (1004)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt251 (base : Word) (s : State) : scalar base s 251 = (
    let next := address base (1008)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt252 (base : Word) (s : State) : scalar base s 252 = (
    let next := address base (1012)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt253 (base : Word) (s : State) : scalar base s 253 = (
    let next := address base (1016)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt254 (base : Word) (s : State) : scalar base s 254 = (
    let next := address base (1020)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt255 (base : Word) (s : State) : scalar base s 255 = (
    let next := address base (1024)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt256 (base : Word) (s : State) : scalar base s 256 = (
    let next := address base (1028)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 40) := rfl

@[simp] theorem scalarAt257 (base : Word) (s : State) : scalar base s 257 = (
    let next := address base (1032)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt258 (base : Word) (s : State) : scalar base s 258 = (
    let next := address base (1036)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt259 (base : Word) (s : State) : scalar base s 259 = (
    let next := address base (1040)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt260 (base : Word) (s : State) : scalar base s 260 = (
    let next := address base (1044)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt261 (base : Word) (s : State) : scalar base s 261 = (
    let next := address base (1048)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) - (r64 s .x5))) := rfl

@[simp] theorem scalarAt262 (base : Word) (s : State) : scalar base s 262 = (
    let next := address base (1052)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x6) &&& 18446744073709551608)) := rfl

@[simp] theorem scalarAt263 (base : Word) (s : State) : scalar base s 263 = (
    let next := address base (1056)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 48) := rfl

@[simp] theorem scalarAt264 (base : Word) (s : State) : scalar base s 264 = (
    let next := address base (1060)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x7) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt265 (base : Word) (s : State) : scalar base s 265 = (
    let next := address base (1064)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt266 (base : Word) (s : State) : scalar base s 266 = (
    let next := address base (1068)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt267 (base : Word) (s : State) : scalar base s 267 = (
    let next := address base (1072)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt268 (base : Word) (s : State) : scalar base s 268 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt269 (base : Word) (s : State) : scalar base s 269 = (
    let next := address base (1080)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 23)).setPC next) := rfl

@[simp] theorem scalarAt270 (base : Word) (s : State) : scalar base s 270 = (
    let next := address base (1084)
    if !s.pstate.z then s.setPC (base+1148) else s.setPC next) := rfl

@[simp] theorem scalarAt271 (base : Word) (s : State) : scalar base s 271 = (
    let next := address base (1088)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 40)).setPC next) := rfl

@[simp] theorem scalarAt272 (base : Word) (s : State) : scalar base s 272 = (
    let next := address base (1092)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt273 (base : Word) (s : State) : scalar base s 273 = (
    let next := address base (1096)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 24) := rfl

@[simp] theorem scalarAt274 (base : Word) (s : State) : scalar base s 274 = (
    let next := address base (1100)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt275 (base : Word) (s : State) : scalar base s 275 = (
    let next := address base (1104)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt276 (base : Word) (s : State) : scalar base s 276 = (
    let next := address base (1108)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 3)).setPC next) := rfl

@[simp] theorem scalarAt277 (base : Word) (s : State) : scalar base s 277 = (
    let next := address base (1112)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt278 (base : Word) (s : State) : scalar base s 278 = (
    let next := address base (1116)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 32) := rfl

@[simp] theorem scalarAt279 (base : Word) (s : State) : scalar base s 279 = (
    let next := address base (1120)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 1)).setPC next) := rfl

@[simp] theorem scalarAt280 (base : Word) (s : State) : scalar base s 280 = (
    let next := address base (1124)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt281 (base : Word) (s : State) : scalar base s 281 = (
    let next := address base (1128)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 257)).setPC next) := rfl

@[simp] theorem scalarAt282 (base : Word) (s : State) : scalar base s 282 = (
    let next := address base (1132)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt283 (base : Word) (s : State) : scalar base s 283 = (
    let next := address base (1136)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 40)) := rfl

@[simp] theorem scalarAt284 (base : Word) (s : State) : scalar base s 284 = (
    let next := address base (1140)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt285 (base : Word) (s : State) : scalar base s 285 = (
    let next := address base (1144)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt286 (base : Word) (s : State) : scalar base s 286 = (
    s.setPC (base+1232)) := rfl

@[simp] theorem scalarAt287 (base : Word) (s : State) : scalar base s 287 = (
    let next := address base (1152)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x4) 24)).setPC next) := rfl

@[simp] theorem scalarAt288 (base : Word) (s : State) : scalar base s 288 = (
    let next := address base (1156)
    if !s.pstate.z then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt289 (base : Word) (s : State) : scalar base s 289 = (
    let next := address base (1160)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) 64)).setPC next) := rfl

@[simp] theorem scalarAt290 (base : Word) (s : State) : scalar base s 290 = (
    let next := address base (1164)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt291 (base : Word) (s : State) : scalar base s 291 = (
    let next := address base (1168)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x2) 1520) := rfl

@[simp] theorem scalarAt292 (base : Word) (s : State) : scalar base s 292 = (
    let next := address base (1172)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) 0)).setPC next) := rfl

@[simp] theorem scalarAt293 (base : Word) (s : State) : scalar base s 293 = (
    let next := address base (1176)
    if s.pstate.z then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt294 (base : Word) (s : State) : scalar base s 294 = (
    let next := address base (1180)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 65536) := rfl

@[simp] theorem scalarAt295 (base : Word) (s : State) : scalar base s 295 = (
    let next := address base (1184)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 ((r64 s .x9) + 65)) := rfl

@[simp] theorem scalarAt296 (base : Word) (s : State) : scalar base s 296 = (
    let next := address base (1188)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x3) (r64 s .x9))).setPC next) := rfl

@[simp] theorem scalarAt297 (base : Word) (s : State) : scalar base s 297 = (
    let next := address base (1192)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt298 (base : Word) (s : State) : scalar base s 298 = (
    let next := address base (1196)
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x5 (r64 s .x0) 56) := rfl

@[simp] theorem scalarAt299 (base : Word) (s : State) : scalar base s 299 = (
    let next := address base (1200)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 65536) := rfl

@[simp] theorem scalarAt300 (base : Word) (s : State) : scalar base s 300 = (
    let next := address base (1204)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x5) (r64 s .x9))).setPC next) := rfl

@[simp] theorem scalarAt301 (base : Word) (s : State) : scalar base s 301 = (
    let next := address base (1208)
    if s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt302 (base : Word) (s : State) : scalar base s 302 = (
    let next := address base (1212)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x6 ((r64 s .x3) - 64)) := rfl

@[simp] theorem scalarAt303 (base : Word) (s : State) : scalar base s 303 = (
    let next := address base (1216)
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x6) (r64 s .x5))).setPC next) := rfl

@[simp] theorem scalarAt304 (base : Word) (s : State) : scalar base s 304 = (
    let next := address base (1220)
    if !s.pstate.c then s.setPC (base+1224) else s.setPC next) := rfl

@[simp] theorem scalarAt305 (base : Word) (s : State) : scalar base s 305 = (
    s.setPC (base+1240)) := rfl

@[simp] theorem scalarAt306 (base : Word) (s : State) : scalar base s 306 = (
    let next := address base (1228)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 2) := rfl

@[simp] theorem scalarAt307 (base : Word) (s : State) : scalar base s 307 = (
    s.setPC (base+1248)) := rfl

@[simp] theorem scalarAt308 (base : Word) (s : State) : scalar base s 308 = (
    let next := address base (1236)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 0) := rfl

@[simp] theorem scalarAt309 (base : Word) (s : State) : scalar base s 309 = (
    s.setPC (base+1248)) := rfl

@[simp] theorem scalarAt310 (base : Word) (s : State) : scalar base s 310 = (
    let next := address base (1244)
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 ((r64 s .x0) + 24)) := rfl

@[simp] theorem scalarAt311 (base : Word) (s : State) : scalar base s 311 = (
    let next := address base (1248)
    (s.writeReg64 .lr next).setPC (base+1264)) := rfl

@[simp] theorem scalarAt312 (base : Word) (s : State) : scalar base s 312 = (
    let next := address base (1252)
    let restored := (s.writeReg64 .sp (address s.sp 16)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl

@[simp] theorem scalarAt313 (base : Word) (s : State) : scalar base s 313 = (
    s.setPC (r64 s .lr)) := rfl

macro "check_event_scalar" pc:ident grant:ident s:ident : tactic =>
  `(tactic| (
  simp only [scalarAt0, scalarAt1, scalarAt2, scalarAt3, scalarAt4, scalarAt5, scalarAt6, scalarAt7, scalarAt8, scalarAt9, scalarAt10, scalarAt11, scalarAt12, scalarAt13, scalarAt14, scalarAt15, scalarAt16, scalarAt17, scalarAt18, scalarAt19, scalarAt20, scalarAt21, scalarAt22, scalarAt23, scalarAt24, scalarAt25, scalarAt26, scalarAt27, scalarAt28, scalarAt29, scalarAt30, scalarAt31, scalarAt32, scalarAt33, scalarAt34, scalarAt35, scalarAt36, scalarAt37, scalarAt38, scalarAt39, scalarAt40, scalarAt41, scalarAt42, scalarAt43, scalarAt44, scalarAt45, scalarAt46, scalarAt47, scalarAt48, scalarAt49, scalarAt50, scalarAt51, scalarAt52, scalarAt53, scalarAt54, scalarAt55, scalarAt56, scalarAt57, scalarAt58, scalarAt59, scalarAt60, scalarAt61, scalarAt62, scalarAt63, scalarAt64, scalarAt65, scalarAt66, scalarAt67, scalarAt68, scalarAt69, scalarAt70, scalarAt71, scalarAt72, scalarAt73, scalarAt74, scalarAt75, scalarAt76, scalarAt77, scalarAt78, scalarAt79, scalarAt80, scalarAt81, scalarAt82, scalarAt83, scalarAt84, scalarAt85, scalarAt86, scalarAt87, scalarAt88, scalarAt89, scalarAt90, scalarAt91, scalarAt92, scalarAt93, scalarAt94, scalarAt95, scalarAt96, scalarAt97, scalarAt98, scalarAt99, scalarAt100, scalarAt101, scalarAt102, scalarAt103, scalarAt104, scalarAt105, scalarAt106, scalarAt107, scalarAt108, scalarAt109, scalarAt110, scalarAt111, scalarAt112, scalarAt113, scalarAt114, scalarAt115, scalarAt116, scalarAt117, scalarAt118, scalarAt119, scalarAt120, scalarAt121, scalarAt122, scalarAt123, scalarAt124, scalarAt125, scalarAt126, scalarAt127, scalarAt128, scalarAt129, scalarAt130, scalarAt131, scalarAt132, scalarAt133, scalarAt134, scalarAt135, scalarAt136, scalarAt137, scalarAt138, scalarAt139, scalarAt140, scalarAt141, scalarAt142, scalarAt143, scalarAt144, scalarAt145, scalarAt146, scalarAt147, scalarAt148, scalarAt149, scalarAt150, scalarAt151, scalarAt152, scalarAt153, scalarAt154, scalarAt155, scalarAt156, scalarAt157, scalarAt158, scalarAt159, scalarAt160, scalarAt161, scalarAt162, scalarAt163, scalarAt164, scalarAt165, scalarAt166, scalarAt167, scalarAt168, scalarAt169, scalarAt170, scalarAt171, scalarAt172, scalarAt173, scalarAt174, scalarAt175, scalarAt176, scalarAt177, scalarAt178, scalarAt179, scalarAt180, scalarAt181, scalarAt182, scalarAt183, scalarAt184, scalarAt185, scalarAt186, scalarAt187, scalarAt188, scalarAt189, scalarAt190, scalarAt191, scalarAt192, scalarAt193, scalarAt194, scalarAt195, scalarAt196, scalarAt197, scalarAt198, scalarAt199, scalarAt200, scalarAt201, scalarAt202, scalarAt203, scalarAt204, scalarAt205, scalarAt206, scalarAt207, scalarAt208, scalarAt209, scalarAt210, scalarAt211, scalarAt212, scalarAt213, scalarAt214, scalarAt215, scalarAt216, scalarAt217, scalarAt218, scalarAt219, scalarAt220, scalarAt221, scalarAt222, scalarAt223, scalarAt224, scalarAt225, scalarAt226, scalarAt227, scalarAt228, scalarAt229, scalarAt230, scalarAt231, scalarAt232, scalarAt233, scalarAt234, scalarAt235, scalarAt236, scalarAt237, scalarAt238, scalarAt239, scalarAt240, scalarAt241, scalarAt242, scalarAt243, scalarAt244, scalarAt245, scalarAt246, scalarAt247, scalarAt248, scalarAt249, scalarAt250, scalarAt251, scalarAt252, scalarAt253, scalarAt254, scalarAt255, scalarAt256, scalarAt257, scalarAt258, scalarAt259, scalarAt260, scalarAt261, scalarAt262, scalarAt263, scalarAt264, scalarAt265, scalarAt266, scalarAt267, scalarAt268, scalarAt269, scalarAt270, scalarAt271, scalarAt272, scalarAt273, scalarAt274, scalarAt275, scalarAt276, scalarAt277, scalarAt278, scalarAt279, scalarAt280, scalarAt281, scalarAt282, scalarAt283, scalarAt284, scalarAt285, scalarAt286, scalarAt287, scalarAt288, scalarAt289, scalarAt290, scalarAt291, scalarAt292, scalarAt293, scalarAt294, scalarAt295, scalarAt296, scalarAt297, scalarAt298, scalarAt299, scalarAt300, scalarAt301, scalarAt302, scalarAt303, scalarAt304, scalarAt305, scalarAt306, scalarAt307, scalarAt308, scalarAt309, scalarAt310, scalarAt311, scalarAt312, scalarAt313]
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


end Libp2p.CheckEvent.ARM64
