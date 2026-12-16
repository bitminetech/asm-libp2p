import Proofs.ChunkTakeARM64Memory

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure Fixed (s t : State) : Prop where
  live : t.status = .Running
  stack : t.sp = frame s
  other : ambient t = ambient {s with sp := frame s}
  regs : Kept s t

structure Args (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b-41552
  memory : t.mem = saved s q
  state : ptr t = ptr s
  request : arg t = arg s
  link : t.readReg64 .lr = b+164

structure Done (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b+164
  memory : t.mem = result s q
  resultZero : ptr t = 0


end Libp2p.ChunkTake.ARM64
