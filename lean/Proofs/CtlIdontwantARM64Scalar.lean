import Proofs.OnStreamCloseARM64Steps
import Models.CtlIdontwantARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.CtlIdontwant.ARM64
open Arm64
open PbNext (Word)
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 0 => read (r64 s .x1) 16 8
  | 3 => read (r64 s .x1) 56 8
  | 4 => read (r64 s .x1) 24 8
  | 8 => write (r64 s .x1) 56
  | 9 => read (r64 s .x1) 32 8
  | 12 => read (r64 s .x1) 0 8
  | 14 => read (r64 s .x1) 8 8
  | 23 => s.mem.canRead ((r64 s .x0) + (r64 s .x3)) 1 = true
  | 63 => s.mem.canRead ((r64 s .x0) + (r64 s .x3)) 1 = true
  | 96 => read (r64 s .x1) 32 8
  | 98 => write (r64 s .x1) 32
  | 102 => read (r64 s .x1) 48 8
  | 106 => read (r64 s .x1) 16 8
  | 110 => write (r64 s .x1) 48
  | 111 => read (r64 s .x1) 40 8
  | 112 => write (r64 s .x8) 0
  | 113 => write (r64 s .x8) 8
  | 115 => s.mem.canRead ((r64 s .x0) + (r64 s .x4)) 1 = true
  | 116 => s.mem.canWrite (r64 s .x8) 1 = true
  | 122 => read (r64 s .x1) 32 8
  | 125 => read (r64 s .x1) 8 8
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x6 (r64 s .x1) 16
  | 1 => cmp (r64 s .x6) 0
  | 2 => if s.pstate.z then s.setPC (base+512) else s.setPC next
  | 3 => load .x6 (r64 s .x1) 56
  | 4 => load .x7 (r64 s .x1) 24
  | 5 => cmp (r64 s .x6) (r64 s .x7)
  | 6 => if s.pstate.c then s.setPC (base+512) else s.setPC next
  | 7 => write .x6 ((r64 s .x6) + 1)
  | 8 => store (r64 s .x1) 56 .x6
  | 9 => load .x6 (r64 s .x1) 32
  | 10 => cmp (r64 s .x6) 0
  | 11 => if s.pstate.z then s.setPC (base+512) else s.setPC next
  | 12 => load .x6 (r64 s .x1) 0
  | 13 => write .x0 ((r64 s .x0) + (r64 s .x6))
  | 14 => load .x8 (r64 s .x1) 8
  | 15 => write .x3 0
  | 16 => write .x9 0
  | 17 => cmp (r64 s .x8) 0
  | 18 => if s.pstate.z then s.setPC (base+348) else s.setPC next
  | 19 => write .x4 0
  | 20 => write .x5 0
  | 21 => cmp (r64 s .x3) (r64 s .x8)
  | 22 => if s.pstate.c then s.setPC (base+340) else s.setPC next
  | 23 => write .x6 ((s.mem.read8 ((r64 s .x0) + (r64 s .x3))).setWidth 64)
  | 24 => write .x3 ((r64 s .x3) + 1)
  | 25 => cmp (r64 s .x4) 63
  | 26 => if s.pstate.z then s.setPC (base+140) else s.setPC next
  | 27 => write .x7 ((r64 s .x6) + 0)
  | 28 => write .x7 ((r64 s .x7) &&& 127)
  | 29 => write .x7 ((r64 s .x7) <<< ((r64 s .x4).toNat % 64))
  | 30 => write .x5 ((r64 s .x5) + (r64 s .x7))
  | 31 => cmp (r64 s .x6) 128
  | 32 => if !s.pstate.c then s.setPC (base+148) else s.setPC next
  | 33 => write .x4 ((r64 s .x4) + 7)
  | 34 => s.setPC (base+84)
  | 35 => cmp (r64 s .x6) 0
  | 36 => if !s.pstate.z then s.setPC (base+340) else s.setPC next
  | 37 => cmp (r64 s .x9) 0
  | 38 => if !s.pstate.z then s.setPC (base+284) else s.setPC next
  | 39 => cmp (r64 s .x5) 8
  | 40 => if !s.pstate.c then s.setPC (base+340) else s.setPC next
  | 41 => write .x9 ((r64 s .x5) + 0)
  | 42 => write .x6 ((r64 s .x5) + 0)
  | 43 => write .x6 ((r64 s .x6) &&& 7)
  | 44 => cmp (r64 s .x6) 0
  | 45 => if s.pstate.z then s.setPC (base+76) else s.setPC next
  | 46 => cmp (r64 s .x6) 2
  | 47 => if s.pstate.z then s.setPC (base+76) else s.setPC next
  | 48 => cmp (r64 s .x6) 1
  | 49 => if s.pstate.z then s.setPC (base+228) else s.setPC next
  | 50 => cmp (r64 s .x6) 5
  | 51 => if !s.pstate.z then s.setPC (base+340) else s.setPC next
  | 52 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 53 => cmp (r64 s .x8) 4
  | 54 => if !s.pstate.c then s.setPC (base+340) else s.setPC next
  | 55 => write .x8 32
  | 56 => s.setPC (base+244)
  | 57 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 58 => cmp (r64 s .x8) 8
  | 59 => if !s.pstate.c then s.setPC (base+340) else s.setPC next
  | 60 => write .x8 64
  | 61 => write .x5 0
  | 62 => write .x4 0
  | 63 => write .x6 ((s.mem.read8 ((r64 s .x0) + (r64 s .x3))).setWidth 64)
  | 64 => write .x6 ((r64 s .x6) <<< ((r64 s .x4).toNat % 64))
  | 65 => write .x5 ((r64 s .x5) + (r64 s .x6))
  | 66 => write .x3 ((r64 s .x3) + 1)
  | 67 => write .x4 ((r64 s .x4) + 8)
  | 68 => cmp (r64 s .x4) (r64 s .x8)
  | 69 => if !s.pstate.z then s.setPC (base+252) else s.setPC next
  | 70 => s.setPC (base+324)
  | 71 => write .x6 ((r64 s .x9) + 0)
  | 72 => write .x6 ((r64 s .x6) &&& 7)
  | 73 => cmp (r64 s .x6) 0
  | 74 => if s.pstate.z then s.setPC (base+324) else s.setPC next
  | 75 => write .x8 ((r64 s .x8) - (r64 s .x3))
  | 76 => cmp (r64 s .x8) (r64 s .x5)
  | 77 => if !s.pstate.c then s.setPC (base+340) else s.setPC next
  | 78 => write .x4 ((r64 s .x3) + 0)
  | 79 => write .x3 ((r64 s .x3) + (r64 s .x5))
  | 80 => s.setPC (base+332)
  | 81 => write .x4 ((r64 s .x5) + 0)
  | 82 => write .x5 0
  | 83 => write .x8 1
  | 84 => s.setPC (base+368)
  | 85 => write .x8 (-1)
  | 86 => s.setPC (base+352)
  | 87 => write .x8 0
  | 88 => write .x9 0
  | 89 => write .x4 0
  | 90 => write .x5 0
  | 91 => write .x3 0
  | 92 => cmp (r64 s .x8) 1
  | 93 => if !s.pstate.z then s.setPC (base+512) else s.setPC next
  | 94 => cmp (r64 s .x9) 10
  | 95 => if !s.pstate.z then s.setPC (base+500) else s.setPC next
  | 96 => load .x6 (r64 s .x1) 32
  | 97 => write .x6 ((r64 s .x6) - 1)
  | 98 => store (r64 s .x1) 32 .x6
  | 99 => write .x6 ((r64 s .x5) - 1)
  | 100 => cmp (r64 s .x6) 32
  | 101 => if s.pstate.c then s.setPC (base+488) else s.setPC next
  | 102 => load .x6 (r64 s .x1) 48
  | 103 => write .x7 48
  | 104 => write .x8 ((r64 s .x6) * (r64 s .x7) + (r64 s .x2))
  | 105 => write .x6 ((r64 s .x6) + 1)
  | 106 => load .x7 (r64 s .x1) 16
  | 107 => cmp (r64 s .x6) (r64 s .x7)
  | 108 => if !s.pstate.z then s.setPC (base+440) else s.setPC next
  | 109 => write .x6 0
  | 110 => store (r64 s .x1) 48 .x6
  | 111 => load .x6 (r64 s .x1) 40
  | 112 => store (r64 s .x8) 0 .x6
  | 113 => store (r64 s .x8) 8 .x5
  | 114 => write .x8 ((r64 s .x8) + 16)
  | 115 => write .x6 ((s.mem.read8 ((r64 s .x0) + (r64 s .x4))).setWidth 64)
  | 116 => (s.setMem (s.mem.write8 (r64 s .x8) ((r64 s .x6).setWidth 8))).setPC next
  | 117 => write .x4 ((r64 s .x4) + 1)
  | 118 => write .x8 ((r64 s .x8) + 1)
  | 119 => write .x5 ((r64 s .x5) - 1)
  | 120 => cmp (r64 s .x5) 0
  | 121 => if !s.pstate.z then s.setPC (base+460) else s.setPC next
  | 122 => load .x6 (r64 s .x1) 32
  | 123 => cmp (r64 s .x6) 0
  | 124 => if s.pstate.z then s.setPC (base+512) else s.setPC next
  | 125 => load .x8 (r64 s .x1) 8
  | 126 => write .x9 0
  | 127 => s.setPC (base+76)
  | 128 => write .x0 0
  | 129 => s.setPC (r64 s .lr)
  | _ => s


end Libp2p.CtlIdontwant.ARM64
