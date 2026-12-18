import Reference.QuicEmit
import Proofs.OnStreamCloseARM64Steps
import Models.QuicEmitARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.QuicEmit.ARM64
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
  | 0 => s.spAligned = true ∧ write (s.sp-128) 0 ∧ write (s.sp-128) 8
  | 1 => s.spAligned = true
  | 2 => s.spAligned = true ∧ write s.sp 16 ∧ write s.sp 24
  | 3 => s.spAligned = true ∧ write s.sp 32 ∧ write s.sp 40
  | 4 => s.spAligned = true ∧ write s.sp 48 ∧ write s.sp 56
  | 5 => s.spAligned = true ∧ write s.sp 64 ∧ write s.sp 72
  | 6 => s.spAligned = true ∧ write s.sp 80 ∧ write s.sp 88
  | 9 => read (r64 s .x1) 0 8 ∧ read (r64 s .x1) 8 8
  | 11 => read (r64 s .x20) 24 8
  | 12 => read (r64 s .x20) 16 8
  | 16 => s.spAligned = true ∧ write s.sp 96
  | 17 => read (r64 s .x27) 1504 8
  | 19 => s.spAligned = true
  | 28 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 29 => read (r64 s .x27) 1504 8
  | 31 => s.spAligned = true
  | 32 => s.spAligned = true
  | 35 => read (r64 s .x27) 1504 8
  | 37 => s.spAligned = true ∧ read s.sp 112 8
  | 43 => write (r64 s .x21) 16
  | 45 => s.spAligned = true ∧ write s.sp 96
  | 47 => s.spAligned = true
  | 48 => s.spAligned = true
  | 50 => s.spAligned = true ∧ read s.sp 104 8
  | 51 => write (r64 s .x21) 24
  | 54 => read (r64 s .x20) 88 8
  | 57 => read (r64 s .x27) 1288 8
  | 58 => read (r64 s .x20) 360 8
  | 63 => read (r64 s .x9) 24 8
  | 64 => read (r64 s .x9) 32 8
  | 71 => read (r64 s .x27) 1504 8
  | 73 => s.spAligned = true
  | 75 => s.spAligned = true ∧ read s.sp 96 8
  | 84 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 85 => read (r64 s .x27) 1504 8
  | 87 => s.spAligned = true
  | 88 => s.spAligned = true
  | 91 => read (r64 s .x27) 1504 8
  | 93 => s.spAligned = true ∧ read s.sp 112 8
  | 99 => write (r64 s .x21) 16
  | 100 => write (r64 s .x21) 24
  | 104 => read (r64 s .x0) 88 8
  | 107 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 108 => s.spAligned = true ∧ write s.sp 112 ∧ write s.sp 120
  | 111 => s.spAligned = true
  | 113 => s.spAligned = true ∧ read s.sp 104 8
  | 114 => read (r64 s .x20) 360 8
  | 116 => write (r64 s .x20) 360
  | 124 => s.spAligned = true ∧ write s.sp 96 ∧ write s.sp 104
  | 125 => read (r64 s .x27) 1504 8
  | 127 => s.spAligned = true
  | 128 => s.spAligned = true
  | 131 => read (r64 s .x27) 1504 8
  | 133 => s.spAligned = true ∧ read s.sp 112 8
  | 138 => write (r64 s .x0) 16
  | 148 => write (r64 s .x20) 24
  | 149 => write (r64 s .x22) 0
  | 151 => s.spAligned = true ∧ read s.sp 80 8 ∧ read s.sp 88 8
  | 152 => s.spAligned = true ∧ read s.sp 64 8 ∧ read s.sp 72 8
  | 153 => s.spAligned = true ∧ read s.sp 48 8 ∧ read s.sp 56 8
  | 154 => s.spAligned = true ∧ read s.sp 32 8 ∧ read s.sp 40 8
  | 155 => s.spAligned = true ∧ read s.sp 16 8 ∧ read s.sp 24 8
  | 156 => s.spAligned = true ∧ read s.sp 0 8 ∧ read s.sp 8 8
  | _ => True

def logic (v : Word) : PState := ⟨v.getMsbD 0,v == 0,false,false⟩

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let f := s.sp - 128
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
  | 8 => write .x22 (r64 s .x2)
  | 9 => ((s.writeReg64 .x19 (s.mem.read64 (address (r64 s .x1) 0))).writeReg64 .x20 (s.mem.read64 (address (r64 s .x1) 8))).setPC next
  | 10 => write .x20 (r64 s .x27 + r64 s .x20)
  | 11 => load .x23 (r64 s .x20) 24
  | 12 => load .x24 (r64 s .x20) 16
  | 13 => (s.setPState (logic (r64 s .x23 &&& 0x20))).setPC next
  | 14 => if s.pstate.z then s.setPC (base+96) else s.setPC next
  | 15 => if r64 s .x24 = 0 then s.setPC (base+88) else s.setPC next
  | 16 => store s.sp 96 .x24
  | 17 => load .x0 (r64 s .x27) 1504
  | 18 => write .x0 (r64 s .x27 + r64 s .x0)
  | 19 => write .x1 (s.sp + 0x60)
  | 20 => (s.writeReg64 .lr next).setPC (base-28816)
  | 21 => if r64 s .x0 ≠ 0 then s.setPC (base+588) else s.setPC next
  | 22 => write .x23 (r64 s .x23 ||| 0x100)
  | 23 => s.setPC (base+580)
  | 24 => (s.setPState (logic (r64 s .x23 &&& 0x2))).setPC next
  | 25 => if s.pstate.z then s.setPC (base+212) else s.setPC next
  | 26 => write .x0 (0x3)
  | 27 => write .x1 (0x20)
  | 28 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x0)).write64 (address s.sp 104) (r64 s .x1))).setPC next
  | 29 => load .x0 (r64 s .x27) 1504
  | 30 => write .x0 (r64 s .x27 + r64 s .x0)
  | 31 => write .x1 (s.sp + 0x60)
  | 32 => write .x2 (s.sp + 0x70)
  | 33 => (s.writeReg64 .lr next).setPC (base-28992)
  | 34 => if r64 s .x0 ≠ 0 then s.setPC (base+160) else s.setPC next
  | 35 => load .x0 (r64 s .x27) 1504
  | 36 => write .x0 (r64 s .x27 + r64 s .x0)
  | 37 => load .x9 s.sp 112
  | 38 => write .x0 (r64 s .x0 + r64 s .x9)
  | 39 => s.setPC (base+164)
  | 40 => write .x0 (0x0)
  | 41 => if r64 s .x0 = 0 then s.setPC (base+588) else s.setPC next
  | 42 => write .x21 (r64 s .x0)
  | 43 => store (r64 s .x21) 16 .x19
  | 44 => write .x3 (r64 s .x20 - r64 s .x27)
  | 45 => store s.sp 96 .x3
  | 46 => write .x0 (r64 s .x27)
  | 47 => write .x1 (s.sp + 0x60)
  | 48 => write .x2 (s.sp + 0x68)
  | 49 => (s.writeReg64 .lr next).setPC (base-73712)
  | 50 => load .x3 s.sp 104
  | 51 => store (r64 s .x21) 24 .x3
  | 52 => write .x23 (r64 s .x23 &&& 0xfffffffffffffffd)
  | 53 => if r64 s .x24 = 0 then s.setPC (base+580) else s.setPC next
  | 54 => load .x9 (r64 s .x20) 88
  | 55 => (s.setPState ((AddWithCarry64 (r64 s .x9) 0x1 false).2)).setPC next
  | 56 => if s.pstate.z then s.setPC (base+472) else s.setPC next
  | 57 => load .x10 (r64 s .x27) 1288
  | 58 => load .x11 (r64 s .x20) 360
  | 59 => ((s.setPState (VarintLength.ARM64.compareFlags (r64 s .x10) (r64 s .x11))).writeReg64 .x25 (r64 s .x10 - r64 s .x11)).setPC next
  | 60 => if !(s.pstate.c && !s.pstate.z) then s.setPC (base+580) else s.setPC next
  | 61 => write .x9 (r64 s .x9 - 0x10)
  | 62 => write .x9 (r64 s .x27 + r64 s .x9)
  | 63 => load .x10 (r64 s .x9) 24
  | 64 => load .x11 (r64 s .x9) 32
  | 65 => write .x10 (r64 s .x10 - r64 s .x11)
  | 66 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x25) (r64 s .x10))).setPC next
  | 67 => write .x25 (if !s.pstate.c then r64 s .x25 else r64 s .x10)
  | 68 => write .x10 (0x4000)
  | 69 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x25) (r64 s .x10))).setPC next
  | 70 => write .x25 (if !s.pstate.c then r64 s .x25 else r64 s .x10)
  | 71 => load .x0 (r64 s .x27) 1504
  | 72 => write .x0 (r64 s .x27 + r64 s .x0)
  | 73 => write .x1 (s.sp + 0x60)
  | 74 => (s.writeReg64 .lr next).setPC (base-29040)
  | 75 => load .x0 s.sp 96
  | 76 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x0) (0x28))).setPC next
  | 77 => if !(s.pstate.c && !s.pstate.z) then s.setPC (base+588) else s.setPC next
  | 78 => write .x0 (r64 s .x0 - 0x28)
  | 79 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x25) (r64 s .x0))).setPC next
  | 80 => write .x25 (if !s.pstate.c then r64 s .x25 else r64 s .x0)
  | 81 => write .x1 (r64 s .x25 + 0x27)
  | 82 => write .x1 (r64 s .x1 &&& 0xfffffffffffffff8)
  | 83 => write .x0 (0x4)
  | 84 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x0)).write64 (address s.sp 104) (r64 s .x1))).setPC next
  | 85 => load .x0 (r64 s .x27) 1504
  | 86 => write .x0 (r64 s .x27 + r64 s .x0)
  | 87 => write .x1 (s.sp + 0x60)
  | 88 => write .x2 (s.sp + 0x70)
  | 89 => (s.writeReg64 .lr next).setPC (base-28992)
  | 90 => if r64 s .x0 ≠ 0 then s.setPC (base+384) else s.setPC next
  | 91 => load .x0 (r64 s .x27) 1504
  | 92 => write .x0 (r64 s .x27 + r64 s .x0)
  | 93 => load .x9 s.sp 112
  | 94 => write .x0 (r64 s .x0 + r64 s .x9)
  | 95 => s.setPC (base+388)
  | 96 => write .x0 (0x0)
  | 97 => if r64 s .x0 = 0 then s.setPC (base+588) else s.setPC next
  | 98 => write .x21 (r64 s .x0)
  | 99 => store (r64 s .x21) 16 .x24
  | 100 => store (r64 s .x21) 24 .x25
  | 101 => write .x0 (r64 s .x20)
  | 102 => write .x1 (r64 s .x21 + 0x20)
  | 103 => write .x2 (r64 s .x25)
  | 104 => load .x3 (r64 s .x0) 88
  | 105 => write .x0 (r64 s .x0 - r64 s .x27)
  | 106 => write .x4 (r64 s .x1 &&& 0x7)
  | 107 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x3)).write64 (address s.sp 104) (r64 s .x2))).setPC next
  | 108 => (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x0)).write64 (address s.sp 120) (r64 s .x4))).setPC next
  | 109 => write .x2 (r64 s .x1 &&& 0xfffffffffffffff8)
  | 110 => write .x0 (r64 s .x27)
  | 111 => write .x1 (s.sp + 0x60)
  | 112 => (s.writeReg64 .lr next).setPC (base-64432)
  | 113 => load .x0 s.sp 104
  | 114 => load .x9 (r64 s .x20) 360
  | 115 => write .x9 (r64 s .x9 + r64 s .x25)
  | 116 => store (r64 s .x20) 360 .x9
  | 117 => s.setPC (base+216)
  | 118 => (s.setPState (logic (r64 s .x23 &&& 0x8))).setPC next
  | 119 => if s.pstate.z then s.setPC (base+560) else s.setPC next
  | 120 => (s.setPState (logic (r64 s .x23 &&& 0x10))).setPC next
  | 121 => if !s.pstate.z then s.setPC (base+560) else s.setPC next
  | 122 => write .x0 (0x5)
  | 123 => write .x1 (0x18)
  | 124 => (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x0)).write64 (address s.sp 104) (r64 s .x1))).setPC next
  | 125 => load .x0 (r64 s .x27) 1504
  | 126 => write .x0 (r64 s .x27 + r64 s .x0)
  | 127 => write .x1 (s.sp + 0x60)
  | 128 => write .x2 (s.sp + 0x70)
  | 129 => (s.writeReg64 .lr next).setPC (base-28992)
  | 130 => if r64 s .x0 ≠ 0 then s.setPC (base+544) else s.setPC next
  | 131 => load .x0 (r64 s .x27) 1504
  | 132 => write .x0 (r64 s .x27 + r64 s .x0)
  | 133 => load .x9 s.sp 112
  | 134 => write .x0 (r64 s .x0 + r64 s .x9)
  | 135 => s.setPC (base+548)
  | 136 => write .x0 (0x0)
  | 137 => if r64 s .x0 = 0 then s.setPC (base+588) else s.setPC next
  | 138 => store (r64 s .x0) 16 .x24
  | 139 => write .x23 (r64 s .x23 ||| 0x10)
  | 140 => write .x10 (0x50)
  | 141 => write .x9 (r64 s .x23 &&& r64 s .x10)
  | 142 => (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (r64 s .x10))).setPC next
  | 143 => if !s.pstate.z then s.setPC (base+580) else s.setPC next
  | 144 => write .x23 (r64 s .x23 ||| 0x100)
  | 145 => write .x9 (0x0)
  | 146 => s.setPC (base+592)
  | 147 => write .x9 (0x1)
  | 148 => store (r64 s .x20) 24 .x23
  | 149 => store (r64 s .x22) 0 .x9
  | 150 => write .x0 (0x0)
  | 151 => ((s.writeReg64 .x27 (s.mem.read64 (address s.sp 80))).writeReg64 .x28 (s.mem.read64 (address s.sp 88))).setPC next
  | 152 => ((s.writeReg64 .x25 (s.mem.read64 (address s.sp 64))).writeReg64 .x26 (s.mem.read64 (address s.sp 72))).setPC next
  | 153 => ((s.writeReg64 .x23 (s.mem.read64 (address s.sp 48))).writeReg64 .x24 (s.mem.read64 (address s.sp 56))).setPC next
  | 154 => ((s.writeReg64 .x21 (s.mem.read64 (address s.sp 32))).writeReg64 .x22 (s.mem.read64 (address s.sp 40))).setPC next
  | 155 => ((s.writeReg64 .x19 (s.mem.read64 (address s.sp 16))).writeReg64 .x20 (s.mem.read64 (address s.sp 24))).setPC next
  | 156 =>
    let restored := (s.writeReg64 .sp (address s.sp 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next
  | 157 => s.setPC (r64 s .lr)
  | _ => s


end Libp2p.QuicEmit.ARM64
