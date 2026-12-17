import Proofs.KeepOutboundARM64Array
import Proofs.SortScoreAddresses
import Proofs.SortScoreARM64Memory
namespace Libp2p.SortScore.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Peer} {k : Nat} {x : Peer}

structure Data (s : State) (q : Request) (xs : List Peer) (m : Memory) : Prop where
  safe : Stable (owned s q) s.mem m
  contents : Contents m.read32 (ptr s) xs
  length : xs.length = q.input.length

theorem Data.score (e : CallBoundary b s q) (z : Data s q xs m) (hx : x ∈ q.input) :
    m.read64 (field (table s) x) = q.score x := by
  have inSlot := e.valid.indexes x hx
  refine (z.safe.read64 ?_).trans (e.scores x hx)
  intro j hj ho
  apply (e.apart _ ho).2
  refine ⟨⟨x.toNat * PeerAt.peerStride + 160 + j,by unfold PeerAt.peerStride; omega⟩,?_⟩
  change field (table s) x + word j = _
  simp only [field,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem listByte (s : State) (hk : k < q.input.length) (j : Fin 4) :
    owned s q (cell (ptr s) k + word j.val) := by
  refine ⟨⟨4*k+j.val,by omega⟩,?_⟩
  simp only [cell,word,BitVec.ofNat_add,BitVec.add_assoc]

open KeepOutbound.ARM64 (write32_outside read32_updated)
open MplexHeader.ARM64.Memory (Agree)

theorem Data.set (e : CallBoundary b s q) (z : Data s q xs m) (hk : k < q.input.length) (v : Peer) :
    Data s q (xs.set k v) (m.write32 (cell (ptr s) k) v) := by
  have outside (a) (ha : ¬owned s q a) : (m.write32 (cell (ptr s) k) v).cells a = m.cells a :=
    write32_outside _ _ _ _ (fun j eq => ha (eq.symm ▸ listByte s hk j))
  refine ⟨⟨?_,?_,?_,?_⟩,?_,by simp [z.length]⟩
  · intro a
    simp only [Memory.write32,write8_perm,z.safe.1 a]
  · intro a n ha
    unfold Memory.write32
    iterate 4 apply MplexHeader.ARM64.Memory.write8_canRead
    exact z.safe.2.1 a n ha
  · intro a n
    simp only [Memory.write32,Memory.canWrite,write8_allPerm]
    exact z.safe.2.2.1 a n
  · exact fun a ha => (outside a ha).trans (z.safe.2.2.2 a ha)
  intro i w hi
  rw [List.getElem?_set] at hi
  by_cases eq : k = i
  · subst i
    have lt : k < xs.length := z.length.symm ▸ hk
    simp [lt] at hi
    rw [read32_updated,hi]
  · simp [eq] at hi
    have ilt : i < q.input.length := z.length ▸ (List.getElem?_eq_some_iff.mp hi).choose
    rw [← z.contents i w hi]
    apply Agree.read32
    rintro a ⟨j,hj,rfl⟩
    exact write32_outside _ _ _ _ (cellApart _ e.valid ilt hk (Ne.symm eq) ⟨j,hj⟩)

end Libp2p.SortScore.ARM64
