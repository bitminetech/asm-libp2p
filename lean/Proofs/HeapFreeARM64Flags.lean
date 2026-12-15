import Proofs.HeapFreeARM64Memory
import Models.HeapFreeARM64Path

namespace Libp2p.HeapFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {k : Block} {r : Chain} {m n : Memory}

theorem isNil (x : Word) : (AddWithCarry64 x 1#64 false).2.z = decide (x = nilLink) := nilFlag x
theorem plus8 (x : Word) (i : Nat) : x + word i + 8#64 = x + word (i+8) := plus x i 8
theorem plus16 (x : Word) (i : Nat) : x + word i + 16#64 = x + word (i+16) := plus x i 16
theorem incOrder (k : Block) : word k.order + 1#64 = word k.parent.order := (BitVec.ofNat_add ..).symm
theorem incHead (k : Block) : head k.order + 8 = head k.parent.order := by
  simp [Block.parent,head,Nat.mul_add,Nat.add_assoc]

end Libp2p.HeapFree.ARM64
