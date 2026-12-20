import Proofs.RpcPartialARM64Scratch

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem Slots.byteAt (h : Slots c s m) (a : Word) (b : Byte)
    (away : ¬covers c.frame 48 a) : Slots c s (m.write8 a b) := by
  apply h.retain
  intro j lo hi al
  apply Unchanged.whole
  intro x hx
  have ne : x ≠ a := by
    intro eq
    subst x
    apply away
    apply hx.slice
    omega
  simp [Arm64.Memory.read8,Arm64.Memory.write8,ne]


theorem Same.single (h : Same c s m) (ok : c.owned x) (b : Byte) : Same c s (m.write8 x b) := by
  apply Shuffle.Delta.trans h
  refine ⟨fun a ha => PeerEvict.ARM64.cellByteWrite _ _ _ _ (fun e => ha (e.symm ▸ ok)),
    fun _ _ => PeerEvict.ARM64.writeByteReadable _ _ _,?_⟩
  intro a n
  simp only [Memory.canWrite,VarintLength.ARM64.write8_allPerm,imp_self]


end Libp2p.RpcPartial.ARM64
