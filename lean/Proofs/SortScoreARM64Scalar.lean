import Proofs.OnStreamCloseARM64Steps
import Models.SortScoreARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.SortScore.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  match i with
  | 0 => read (r64 s .x1) 0 8
  | 4 => s.mem.canRead ((r64 s .x0) + ((r64 s .x3) <<< 2)) 4 = true
  | 8 => read (r64 s .x6) 160 8
  | 27 => s.mem.canRead ((r64 s .x0) + ((r64 s .x10) <<< 2)) 4 = true
  | 31 => read (r64 s .x7) 160 8
  | 49 => s.mem.canRead ((r64 s .x0) + ((r64 s .x10) <<< 2)) 4 = true
  | 50 => s.mem.canWrite ((r64 s .x0) + ((r64 s .x4) <<< 2)) 4 = true
  | 53 => s.mem.canWrite ((r64 s .x0) + ((r64 s .x4) <<< 2)) 4 = true
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => load .x1 (r64 s .x1) 0
  | 1 => write .x3 1
  | 2 => cmp (r64 s .x3) (r64 s .x1)
  | 3 => if s.pstate.c then s.setPC (base+224) else s.setPC next
  | 4 => write .x5 ((s.mem.read32 ((r64 s .x0) + ((r64 s .x3) <<< 2))).setWidth 64)
  | 5 => write .x9 184
  | 6 => write .x6 ((r64 s .x5) * (r64 s .x9))
  | 7 => write .x6 ((r64 s .x6) + (r64 s .x2))
  | 8 => load .x6 (r64 s .x6) 160
  | 9 => write .x9 9223372036854775808
  | 10 => cmp (r64 s .x6) (r64 s .x9)
  | 11 => if !s.pstate.c then s.setPC (base+68) else s.setPC next
  | 12 => write .x9 18442240474082181120
  | 13 => cmp (r64 s .x9) (r64 s .x6)
  | 14 => if !s.pstate.c then s.setPC (base+92) else s.setPC next
  | 15 => write .x6 (0 - (r64 s .x6))
  | 16 => s.setPC (base+96)
  | 17 => write .x9 9218868437227405312
  | 18 => cmp (r64 s .x9) (r64 s .x6)
  | 19 => if !s.pstate.c then s.setPC (base+92) else s.setPC next
  | 20 => write .x9 9223372036854775808
  | 21 => write .x6 ((r64 s .x6) + (r64 s .x9))
  | 22 => s.setPC (base+96)
  | 23 => write .x6 18446744073709551615
  | 24 => write .x4 (r64 s .x3)
  | 25 => if (r64 s .x4) = 0 then s.setPC (base+212) else s.setPC next
  | 26 => write .x10 ((r64 s .x4) - 1)
  | 27 => write .x7 ((s.mem.read32 ((r64 s .x0) + ((r64 s .x10) <<< 2))).setWidth 64)
  | 28 => write .x9 184
  | 29 => write .x7 ((r64 s .x7) * (r64 s .x9))
  | 30 => write .x7 ((r64 s .x7) + (r64 s .x2))
  | 31 => load .x7 (r64 s .x7) 160
  | 32 => write .x9 9223372036854775808
  | 33 => cmp (r64 s .x7) (r64 s .x9)
  | 34 => if !s.pstate.c then s.setPC (base+160) else s.setPC next
  | 35 => write .x9 18442240474082181120
  | 36 => cmp (r64 s .x9) (r64 s .x7)
  | 37 => if !s.pstate.c then s.setPC (base+184) else s.setPC next
  | 38 => write .x7 (0 - (r64 s .x7))
  | 39 => s.setPC (base+188)
  | 40 => write .x9 9218868437227405312
  | 41 => cmp (r64 s .x9) (r64 s .x7)
  | 42 => if !s.pstate.c then s.setPC (base+184) else s.setPC next
  | 43 => write .x9 9223372036854775808
  | 44 => write .x7 ((r64 s .x7) + (r64 s .x9))
  | 45 => s.setPC (base+188)
  | 46 => write .x7 0
  | 47 => cmp (r64 s .x7) (r64 s .x6)
  | 48 => if s.pstate.c then s.setPC (base+212) else s.setPC next
  | 49 => write .x8 ((s.mem.read32 ((r64 s .x0) + ((r64 s .x10) <<< 2))).setWidth 64)
  | 50 => (s.setMem (s.mem.write32 ((r64 s .x0) + ((r64 s .x4) <<< 2)) ((r64 s .x8).setWidth 32))).setPC next
  | 51 => write .x4 (r64 s .x10)
  | 52 => s.setPC (base+100)
  | 53 => (s.setMem (s.mem.write32 ((r64 s .x0) + ((r64 s .x4) <<< 2)) ((r64 s .x5).setWidth 32))).setPC next
  | 54 => write .x3 ((r64 s .x3) + 1)
  | 55 => s.setPC (base+8)
  | 56 => write .x0 0
  | 57 => s.setPC (r64 s .lr)
  | _ => s


end Libp2p.SortScore.ARM64
