import Proofs.OnStreamCloseARM64Steps
import Models.CandidatesARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.Candidates.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def address (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
abbrev r64 := State.readReg64
def allowed (s : State) (i : Nat) : Prop :=
  let read := fun base off width => s.mem.canRead (address base off) width = true
  let write := fun base off => s.mem.canWrite (address base off) 8 = true
  match i with
  | 2 => read (r64 s .x2) 0 8
  | 5 => read (r64 s .x0) 4 4
  | 8 => read (r64 s .x0) 72 8
  | 11 => read (r64 s .x0) 80 8
  | 15 => read (r64 s .x2) 16 8
  | 20 => read (r64 s .x1) 0 8
  | 21 => read (r64 s .x2) 16 8
  | 27 => read (r64 s .x2) 24 8
  | 33 => read (r64 s .x1) 16 8
  | 34 => read (r64 s .x2) 40 8
  | 37 => read (r64 s .x0) 160 8
  | 53 => read (r64 s .x2) 32 8
  | 71 => s.mem.canWrite ((r64 s .x3) + ((r64 s .x5) <<< 2)) 4 = true
  | 75 => read (r64 s .x2) 8 8
  | 78 => write (r64 s .x2) 0
  | _ => True

def scalar (base : Word) (s : State) (i : Nat) : State :=
  let next := address base (4*(i+1))
  let write := fun r w => (s.writeReg64 r w).setPC next
  let load := fun r b o => write r (s.mem.read64 (address b o))
  let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
  let cmp := fun a b => (s.setPState (VarintLength.ARM64.compareFlags a b)).setPC next
  match i with
  | 0 => write .x4 0
  | 1 => write .x5 0
  | 2 => load .x6 (r64 s .x2) 0
  | 3 => cmp (r64 s .x4) (r64 s .x6)
  | 4 => if s.pstate.c then s.setPC (base+312) else s.setPC next
  | 5 => write .x6 ((s.mem.read32 (address (r64 s .x0) 4)).setWidth 64)
  | 6 => cmp (r64 s .x6) 1
  | 7 => if !s.pstate.z then s.setPC (base+292) else s.setPC next
  | 8 => load .x6 (r64 s .x0) 72
  | 9 => write .x7 ((r64 s .x6) &&& 2)
  | 10 => if (r64 s .x7) = 0 then s.setPC (base+292) else s.setPC next
  | 11 => load .x7 (r64 s .x0) 80
  | 12 => write .x9 18446744073709551615
  | 13 => cmp (r64 s .x7) (r64 s .x9)
  | 14 => if s.pstate.z then s.setPC (base+292) else s.setPC next
  | 15 => load .x7 (r64 s .x2) 16
  | 16 => write .x7 ((r64 s .x7) &&& 512)
  | 17 => if (r64 s .x7) = 0 then s.setPC (base+80) else s.setPC next
  | 18 => write .x6 ((r64 s .x6) &&& 1)
  | 19 => if (r64 s .x6) = 0 then s.setPC (base+292) else s.setPC next
  | 20 => load .x6 (r64 s .x1) 0
  | 21 => load .x7 (r64 s .x2) 16
  | 22 => write .x7 ((r64 s .x7) ||| 1)
  | 23 => write .x7 ((r64 s .x7) &&& 255)
  | 24 => write .x9 ((r64 s .x6) &&& (r64 s .x7))
  | 25 => cmp (r64 s .x9) (r64 s .x7)
  | 26 => if !s.pstate.z then s.setPC (base+292) else s.setPC next
  | 27 => load .x7 (r64 s .x2) 24
  | 28 => write .x9 ((r64 s .x7) &&& 255)
  | 29 => write .x9 ((r64 s .x6) &&& (r64 s .x9))
  | 30 => if (r64 s .x9) ≠ 0 then s.setPC (base+292) else s.setPC next
  | 31 => write .x7 ((r64 s .x7) &&& 256)
  | 32 => if (r64 s .x7) = 0 then s.setPC (base+148) else s.setPC next
  | 33 => load .x6 (r64 s .x1) 16
  | 34 => load .x7 (r64 s .x2) 40
  | 35 => cmp (r64 s .x7) (r64 s .x6)
  | 36 => if !s.pstate.c then s.setPC (base+292) else s.setPC next
  | 37 => load .x6 (r64 s .x0) 160
  | 38 => write .x9 9223372036854775808
  | 39 => cmp (r64 s .x6) (r64 s .x9)
  | 40 => if !s.pstate.c then s.setPC (base+184) else s.setPC next
  | 41 => write .x9 18442240474082181120
  | 42 => cmp (r64 s .x9) (r64 s .x6)
  | 43 => if !s.pstate.c then s.setPC (base+208) else s.setPC next
  | 44 => write .x6 (0 - (r64 s .x6))
  | 45 => s.setPC (base+212)
  | 46 => write .x9 9218868437227405312
  | 47 => cmp (r64 s .x9) (r64 s .x6)
  | 48 => if !s.pstate.c then s.setPC (base+208) else s.setPC next
  | 49 => write .x9 9223372036854775808
  | 50 => write .x6 ((r64 s .x6) + (r64 s .x9))
  | 51 => s.setPC (base+212)
  | 52 => write .x6 18446744073709551615
  | 53 => load .x7 (r64 s .x2) 32
  | 54 => write .x9 9223372036854775808
  | 55 => cmp (r64 s .x7) (r64 s .x9)
  | 56 => if !s.pstate.c then s.setPC (base+248) else s.setPC next
  | 57 => write .x9 18442240474082181120
  | 58 => cmp (r64 s .x9) (r64 s .x7)
  | 59 => if !s.pstate.c then s.setPC (base+272) else s.setPC next
  | 60 => write .x7 (0 - (r64 s .x7))
  | 61 => s.setPC (base+276)
  | 62 => write .x9 9218868437227405312
  | 63 => cmp (r64 s .x9) (r64 s .x7)
  | 64 => if !s.pstate.c then s.setPC (base+272) else s.setPC next
  | 65 => write .x9 9223372036854775808
  | 66 => write .x7 ((r64 s .x7) + (r64 s .x9))
  | 67 => s.setPC (base+276)
  | 68 => write .x7 0
  | 69 => cmp (r64 s .x6) (r64 s .x7)
  | 70 => if !s.pstate.c then s.setPC (base+292) else s.setPC next
  | 71 => (s.setMem (s.mem.write32 ((r64 s .x3) + ((r64 s .x5) <<< 2)) ((r64 s .x4).setWidth 32))).setPC next
  | 72 => write .x5 ((r64 s .x5) + 1)
  | 73 => write .x4 ((r64 s .x4) + 1)
  | 74 => write .x0 ((r64 s .x0) + 184)
  | 75 => load .x6 (r64 s .x2) 8
  | 76 => write .x1 ((r64 s .x1) + (r64 s .x6))
  | 77 => s.setPC (base+8)
  | 78 => store (r64 s .x2) 0 .x5
  | 79 => write .x0 0
  | 80 => s.setPC (r64 s .lr)
  | _ => s


end Libp2p.Candidates.ARM64
