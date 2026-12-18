import Reference.YamuxEmit
import Proofs.OnStreamCloseARM64Steps
import Models.YamuxEmitARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.YamuxEmit.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => s.spAligned = true ∧ write (s.sp-160) 0 ∧ write (s.sp-160) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 5 => s.spAligned = true ∧ write s.sp 64 ∧ write s.sp 72
  | 6 => s.spAligned = true ∧ write s.sp 80 ∧ write s.sp 88
  | 9 => read (r64 s .x1) 0 8 ∧ read (r64 s .x1) 8 8
  | 10 => read (r64 s .x1) 16 8 ∧ read (r64 s .x1) 24 8
  | 16 => read (r64 s .x20) 24 8
  | 17 => read (r64 s .x20) 16 8
  | 28 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 29 => s.spAligned = true ∧ write s.sp 112 ∧ write s.sp 120
  | 30 => s.spAligned = true ∧ write s.sp 144
  | 31 => s.spAligned = true
  | 32 => s.spAligned = true
  | 33 => s.spAligned = true
  | 34 => s.spAligned = true
  | 35 => s.spAligned = true
  | 37 => s.spAligned = true ∧ read s.sp 144 8
  | 38 => s.spAligned = true ∧ read s.sp 128 8
  | 39 => write (r64 s .x0) 0
  | 40 => s.spAligned = true ∧ s.mem.canRead (address s.sp 136) 4 = true
  | 41 => s.mem.canWrite (address (r64 s .x0) 8) 4 = true
  | 60 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 61 => s.spAligned = true ∧ write s.sp 112 ∧ write s.sp 120
  | 62 => s.spAligned = true ∧ write s.sp 144
  | 63 => s.spAligned = true
  | 64 => s.spAligned = true
  | 65 => s.spAligned = true
  | 66 => s.spAligned = true
  | 67 => s.spAligned = true
  | 69 => s.spAligned = true ∧ read s.sp 144 8
  | 70 => s.spAligned = true ∧ read s.sp 128 8
  | 71 => write (r64 s .x0) 0
  | 72 => s.spAligned = true ∧ s.mem.canRead (address s.sp 136) 4 = true
  | 73 => s.mem.canWrite (address (r64 s .x0) 8) 4 = true
  | 78 => read (r64 s .x19) 1536 8
  | 80 => write (r64 s .x19) 1536
  | 82 => read (r64 s .x20) 80 8
  | 93 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 94 => s.spAligned = true ∧ write s.sp 112 ∧ write s.sp 120
  | 95 => s.spAligned = true ∧ write s.sp 144
  | 96 => s.spAligned = true
  | 97 => s.spAligned = true
  | 98 => s.spAligned = true
  | 99 => s.spAligned = true
  | 100 => s.spAligned = true
  | 102 => s.spAligned = true ∧ read s.sp 144 8
  | 103 => s.spAligned = true ∧ read s.sp 128 8
  | 104 => write (r64 s .x0) 0
  | 105 => s.spAligned = true ∧ s.mem.canRead (address s.sp 136) 4 = true
  | 106 => s.mem.canWrite (address (r64 s .x0) 8) 4 = true
  | 109 => read (r64 s .x20) 80 8
  | 110 => read (r64 s .x20) 72 8
  | 112 => write (r64 s .x20) 72
  | 113 => write (r64 s .x20) 80
  | 114 => read (r64 s .x20) 88 8
  | 117 => read (r64 s .x20) 64 8
  | 127 => read (r64 s .x0) 88 8
  | 130 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 131 => s.spAligned = true ∧ write s.sp 112 ∧ write s.sp 120
  | 134 => s.spAligned = true
  | 136 => s.spAligned = true ∧ read s.sp 104 8
  | 143 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 144 => s.spAligned = true ∧ write s.sp 112 ∧ write s.sp 120
  | 145 => s.spAligned = true ∧ write s.sp 144
  | 146 => s.spAligned = true
  | 147 => s.spAligned = true
  | 148 => s.spAligned = true
  | 149 => s.spAligned = true
  | 150 => s.spAligned = true
  | 152 => s.spAligned = true ∧ read s.sp 144 8
  | 153 => s.spAligned = true ∧ read s.sp 128 8
  | 154 => write (r64 s .x0) 0
  | 155 => s.spAligned = true ∧ s.mem.canRead (address s.sp 136) 4 = true
  | 156 => s.mem.canWrite (address (r64 s .x0) 8) 4 = true
  | 159 => read (r64 s .x20) 64 8
  | 161 => write (r64 s .x20) 64
  | 175 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 176 => s.spAligned = true ∧ write s.sp 112 ∧ write s.sp 120
  | 177 => s.spAligned = true ∧ write s.sp 144
  | 178 => s.spAligned = true
  | 179 => s.spAligned = true
  | 180 => s.spAligned = true
  | 181 => s.spAligned = true
  | 182 => s.spAligned = true
  | 184 => s.spAligned = true ∧ read s.sp 144 8
  | 185 => s.spAligned = true ∧ read s.sp 128 8
  | 186 => write (r64 s .x0) 0
  | 187 => s.spAligned = true ∧ s.mem.canRead (address s.sp 136) 4 = true
  | 188 => s.mem.canWrite (address (r64 s .x0) 8) 4 = true
  | 197 => write (r64 s .x20) 24
  | 199 => write (r64 s .x28) 0
  | 201 => s.spAligned = true ∧ read s.sp 80 8 ∧ read s.sp 88 8
  | 202 => s.spAligned = true ∧ read s.sp 64 8 ∧ read s.sp 72 8
  | 203 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 204 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 205 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 206 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 160
  let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
  match i with
  | 0 => ((s.setMem pair).writeReg64 .sp f).setPC next
  | 1 => write (.gpr 29) s.sp
  | 2 => (s.setMem ((s.mem.write64 (address s.sp 16) (r64 s .x19)).write64 (address s.sp 24) (r64 s .x20))).setPC next
  | 3 => (s.setMem ((s.mem.write64 (address s.sp 32) (r64 s .x21)).write64 (address s.sp 40) (r64 s .x22))).setPC next
  | 4 => (s.setMem ((s.mem.write64 (address s.sp 48) (r64 s .x23)).write64 (address s.sp 56) (r64 s .x24))).setPC next
  | 5 => (s.setMem ((s.mem.write64 (address s.sp 64) (r64 s .x25)).write64 (address s.sp 72) (r64 s .x26))).setPC next
  | 6 => (s.setMem ((s.mem.write64 (address s.sp 80) (r64 s .x27)).write64 (address s.sp 88) (r64 s .x28))).setPC next
  | 7 => write .x27 (r64 s .x0)
  | 8 => write .x28 (r64 s .x3)
  | 9 => ((s.writeReg64 .x19 (s.mem.read64 (address (r64 s .x1) 0))).writeReg64 .x20 (s.mem.read64 (address (r64 s .x1) 8))).setPC next
  | 10 => ((s.writeReg64 .x26 (s.mem.read64 (address (r64 s .x1) 16))).writeReg64 .x22 (s.mem.read64 (address (r64 s .x1) 24))).setPC next
  | 11 => write .x19 (r64 s .x27 + r64 s .x19)
  | 12 => write .x20 (r64 s .x27 + r64 s .x20)
  | 13 => write .x21 (r64 s .x2 + r64 s .x26)
  | 14 => write .x26 (r64 s .x21)
  | 15 => write .x22 (r64 s .x21 + r64 s .x22)
  | 16 => load .x23 (r64 s .x20) 24
  | 17 => load .x24 (r64 s .x20) 16
  | 18 => (s.setPState (logic (r64 s .x23 &&& 0x20))).setPC next
  | 19 => if s.pstate.z then s.setPC (base+184) else s.setPC next
  | 20 => write .x9 (r64 s .x22 - r64 s .x21)
  | 21 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0xc))).setPC next
  | 22 => if !s.pstate.c then s.setPC (base+788) else s.setPC next
  | 23 => write .x0 (r64 s .x21)
  | 24 => write .x1 (0x1)
  | 25 => write .x2 (0x8)
  | 26 => write .x3 (r64 s .x24)
  | 27 => write .x4 (0x0)
  | 28 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next
  | 29 => (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next
  | 30 => store s.sp 144 .x0
  | 31 => write .x0 (s.sp + 0x60)
  | 32 => write .x1 (s.sp + 0x68)
  | 33 => write .x2 (s.sp + 0x70)
  | 34 => write .x3 (s.sp + 0x78)
  | 35 => write .x4 (s.sp + 0x80)
  | 36 => (s.writeReg64 .lr next).setPC (base-288)
  | 37 => load .x0 s.sp 144
  | 38 => load .x9 s.sp 128
  | 39 => store (r64 s .x0) 0 .x9
  | 40 => write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)
  | 41 => (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next
  | 42 => write .x0 (r64 s .x0 + 0xc)
  | 43 => write .x21 (r64 s .x0)
  | 44 => write .x23 (r64 s .x23 ||| 0x100)
  | 45 => s.setPC (base+788)
  | 46 => (s.setPState (logic (r64 s .x23 &&& 0x6))).setPC next
  | 47 => if s.pstate.z then s.setPC (base+328) else s.setPC next
  | 48 => write .x9 (r64 s .x22 - r64 s .x21)
  | 49 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0xc))).setPC next
  | 50 => if !s.pstate.c then s.setPC (base+788) else s.setPC next
  | 51 => write .x2 (r64 s .x23 &&& 0x2)
  | 52 => write .x2 (r64 s .x2 >>> (1 : Nat))
  | 53 => (s.setPState (logic (r64 s .x23 &&& 0x4))).setPC next
  | 54 => write .x9 (0x2)
  | 55 => write .x2 (if !s.pstate.z then r64 s .x9 else r64 s .x2)
  | 56 => write .x0 (r64 s .x21)
  | 57 => write .x1 (0x1)
  | 58 => write .x3 (r64 s .x24)
  | 59 => write .x4 (0x0)
  | 60 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next
  | 61 => (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next
  | 62 => store s.sp 144 .x0
  | 63 => write .x0 (s.sp + 0x60)
  | 64 => write .x1 (s.sp + 0x68)
  | 65 => write .x2 (s.sp + 0x70)
  | 66 => write .x3 (s.sp + 0x78)
  | 67 => write .x4 (s.sp + 0x80)
  | 68 => (s.writeReg64 .lr next).setPC (base-288)
  | 69 => load .x0 s.sp 144
  | 70 => load .x9 s.sp 128
  | 71 => store (r64 s .x0) 0 .x9
  | 72 => write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)
  | 73 => (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next
  | 74 => write .x0 (r64 s .x0 + 0xc)
  | 75 => write .x21 (r64 s .x0)
  | 76 => (s.setPState (logic (r64 s .x23 &&& 0x4))).setPC next
  | 77 => if s.pstate.z then s.setPC (base+324) else s.setPC next
  | 78 => load .x9 (r64 s .x19) 1536
  | 79 => write .x9 (r64 s .x9 - 0x1)
  | 80 => store (r64 s .x19) 1536 .x9
  | 81 => write .x23 (r64 s .x23 &&& 0xfffffffffffffff9)
  | 82 => load .x9 (r64 s .x20) 80
  | 83 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (65536))).setPC next
  | 84 => if !s.pstate.c then s.setPC (base+456) else s.setPC next
  | 85 => write .x10 (r64 s .x22 - r64 s .x21)
  | 86 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x10) (0xc))).setPC next
  | 87 => if !s.pstate.c then s.setPC (base+788) else s.setPC next
  | 88 => write .x0 (r64 s .x21)
  | 89 => write .x1 (0x1)
  | 90 => write .x2 (0x0)
  | 91 => write .x3 (r64 s .x24)
  | 92 => write .x4 (r64 s .x9)
  | 93 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next
  | 94 => (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next
  | 95 => store s.sp 144 .x0
  | 96 => write .x0 (s.sp + 0x60)
  | 97 => write .x1 (s.sp + 0x68)
  | 98 => write .x2 (s.sp + 0x70)
  | 99 => write .x3 (s.sp + 0x78)
  | 100 => write .x4 (s.sp + 0x80)
  | 101 => (s.writeReg64 .lr next).setPC (base-288)
  | 102 => load .x0 s.sp 144
  | 103 => load .x9 s.sp 128
  | 104 => store (r64 s .x0) 0 .x9
  | 105 => write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)
  | 106 => (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next
  | 107 => write .x0 (r64 s .x0 + 0xc)
  | 108 => write .x21 (r64 s .x0)
  | 109 => load .x9 (r64 s .x20) 80
  | 110 => load .x10 (r64 s .x20) 72
  | 111 => write .x10 (r64 s .x10 + r64 s .x9)
  | 112 => store (r64 s .x20) 72 .x10
  | 113 => store (r64 s .x20) 80 .xzr
  | 114 => load .x9 (r64 s .x20) 88
  | 115 => (s.setPState ((AddWithCarry64 (r64 s .x9) 0x1 false).2)).setPC next
  | 116 => if s.pstate.z then s.setPC (base+652) else s.setPC next
  | 117 => load .x10 (r64 s .x20) 64
  | 118 => if r64 s .x10 = 0 then s.setPC (base+788) else s.setPC next
  | 119 => write .x11 (r64 s .x22 - r64 s .x21)
  | 120 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) (0xd))).setPC next
  | 121 => if !s.pstate.c then s.setPC (base+788) else s.setPC next
  | 122 => write .x11 (r64 s .x11 - 0xc)
  | 123 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x10) (r64 s .x11))).setPC next
  | 124 => write .x2 (if !s.pstate.c then r64 s .x10 else r64 s .x11)
  | 125 => write .x0 (r64 s .x20)
  | 126 => write .x1 (r64 s .x21 + 0xc)
  | 127 => load .x3 (r64 s .x0) 88
  | 128 => write .x0 (r64 s .x0 - r64 s .x27)
  | 129 => write .x4 (r64 s .x1 &&& 0x7)
  | 130 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x3)).write64 (address s.sp 104) (r64 s .x2))).setPC next
  | 131 => (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x0)).write64 (address s.sp 120) (r64 s .x4))).setPC next
  | 132 => write .x2 (r64 s .x1 &&& 0xfffffffffffffff8)
  | 133 => write .x0 (r64 s .x27)
  | 134 => write .x1 (s.sp + 0x60)
  | 135 => (s.writeReg64 .lr next).setPC (base-176)
  | 136 => load .x0 s.sp 104
  | 137 => write .x25 (r64 s .x0)
  | 138 => write .x4 (r64 s .x0)
  | 139 => write .x0 (r64 s .x21)
  | 140 => write .x1 (0x0)
  | 141 => write .x2 (0x0)
  | 142 => write .x3 (r64 s .x24)
  | 143 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next
  | 144 => (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next
  | 145 => store s.sp 144 .x0
  | 146 => write .x0 (s.sp + 0x60)
  | 147 => write .x1 (s.sp + 0x68)
  | 148 => write .x2 (s.sp + 0x70)
  | 149 => write .x3 (s.sp + 0x78)
  | 150 => write .x4 (s.sp + 0x80)
  | 151 => (s.writeReg64 .lr next).setPC (base-288)
  | 152 => load .x0 s.sp 144
  | 153 => load .x9 s.sp 128
  | 154 => store (r64 s .x0) 0 .x9
  | 155 => write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)
  | 156 => (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next
  | 157 => write .x0 (r64 s .x0 + 0xc)
  | 158 => write .x21 (r64 s .x0 + r64 s .x25)
  | 159 => load .x9 (r64 s .x20) 64
  | 160 => write .x9 (r64 s .x9 - r64 s .x25)
  | 161 => store (r64 s .x20) 64 .x9
  | 162 => s.setPC (base+456)
  | 163 => (s.setPState (logic (r64 s .x23 &&& 0x8))).setPC next
  | 164 => if s.pstate.z then s.setPC (base+768) else s.setPC next
  | 165 => (s.setPState (logic (r64 s .x23 &&& 0x10))).setPC next
  | 166 => if !s.pstate.z then s.setPC (base+768) else s.setPC next
  | 167 => write .x9 (r64 s .x22 - r64 s .x21)
  | 168 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0xc))).setPC next
  | 169 => if !s.pstate.c then s.setPC (base+788) else s.setPC next
  | 170 => write .x0 (r64 s .x21)
  | 171 => write .x1 (0x1)
  | 172 => write .x2 (0x4)
  | 173 => write .x3 (r64 s .x24)
  | 174 => write .x4 (0x0)
  | 175 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next
  | 176 => (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next
  | 177 => store s.sp 144 .x0
  | 178 => write .x0 (s.sp + 0x60)
  | 179 => write .x1 (s.sp + 0x68)
  | 180 => write .x2 (s.sp + 0x70)
  | 181 => write .x3 (s.sp + 0x78)
  | 182 => write .x4 (s.sp + 0x80)
  | 183 => (s.writeReg64 .lr next).setPC (base-288)
  | 184 => load .x0 s.sp 144
  | 185 => load .x9 s.sp 128
  | 186 => store (r64 s .x0) 0 .x9
  | 187 => write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)
  | 188 => (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next
  | 189 => write .x0 (r64 s .x0 + 0xc)
  | 190 => write .x21 (r64 s .x0)
  | 191 => write .x23 (r64 s .x23 ||| 0x10)
  | 192 => write .x10 (0x50)
  | 193 => write .x9 (r64 s .x23 &&& r64 s .x10)
  | 194 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (r64 s .x10))).setPC next
  | 195 => if !s.pstate.z then s.setPC (base+788) else s.setPC next
  | 196 => write .x23 (r64 s .x23 ||| 0x100)
  | 197 => store (r64 s .x20) 24 .x23
  | 198 => write .x9 (r64 s .x21 - r64 s .x26)
  | 199 => store (r64 s .x28) 0 .x9
  | 200 => write .x0 (0x0)
  | 201 => ((s.writeReg64 .x27 (s.mem.read64 (address s.sp 80))).writeReg64 .x28 (s.mem.read64 (address s.sp 88))).setPC next
  | 202 => ((s.writeReg64 .x25 (s.mem.read64 (address s.sp 64))).writeReg64 .x26 (s.mem.read64 (address s.sp 72))).setPC next
  | 203 => ((s.writeReg64 .x23 (s.mem.read64 (address s.sp 48))).writeReg64 .x24 (s.mem.read64 (address s.sp 56))).setPC next
  | 204 => ((s.writeReg64 .x21 (s.mem.read64 (address s.sp 32))).writeReg64 .x22 (s.mem.read64 (address s.sp 40))).setPC next
  | 205 => ((s.writeReg64 .x19 (s.mem.read64 (address s.sp 16))).writeReg64 .x20 (s.mem.read64 (address s.sp 24))).setPC next
  | 206 =>
    let restored := (s.writeReg64 .sp (address s.sp 160)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 207 => s.setPC (r64 s .lr)
  | _ => s


end Libp2p.YamuxEmit.ARM64
