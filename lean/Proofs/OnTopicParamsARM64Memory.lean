import Proofs.OnTopicParamsARM64Segments
import Proofs.OnTopicParamsReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.OnTopicParams.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem image_transport {base : Word} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩




theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))


theorem initial (s : State) (q : Request) : Stable (owned s q) s.mem s.mem :=
  Stable.refl _ _

theorem storeStable (st : Stable (owned s q) s.mem n)
    {x : Word} (hx : writable s q x) (v : Word) :
    Stable (owned s q) s.mem (Memory.write64 n x v) :=
  st.word fun _ ha => .inr ⟨x,hx,ha⟩

theorem outStable (st : Stable (owned s q) s.mem n) (v : Word) :
    Stable (owned s q) s.mem (Memory.write64 n (input s) v) :=
  st.word fun _ ha => .inl ha

theorem available {i : Nat} (hi : i < q.entries.length) :
    writable s q (record (ptr s) q i) ∧ writable s q (record (ptr s) q i+8) ∧
    ∀ j < 55, writable s q (record (ptr s) q i+16+displacement j) :=
  ⟨⟨i,hi,.inl rfl⟩,⟨i,hi,.inr (.inl rfl)⟩,fun j hj => ⟨i,hi,.inr (.inr ⟨j,hj,rfl⟩)⟩⟩

theorem sourceWord (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) {j : Nat} (hj : j < 55) :
    n.read64 ((arg s) + displacement j) = keyWord q j :=
  (st.read64 (fun i hi => e.keyApart j hj _ ⟨⟨i,hi⟩,rfl⟩)).trans (e.key j hj)

theorem payloadStable {i j : Nat} (hi : i < q.entries.length) (hj : j < 55)
    (st : Stable (owned s q) s.mem n) :
    Stable (owned s q) s.mem (Memory.write64 n (record (ptr s) q i+16+displacement j) (keyWord q j)) :=
  storeStable st ((available hi).2.2 j hj) _

theorem markedStable {i : Nat} (hi : i < q.entries.length) :
    Stable (owned s q) s.mem (header Memory.write64 (record (ptr s) q i) s.mem) :=
  storeStable (storeStable (initial s q) (available (s := s) hi).1 1) (available (s := s) hi).2.1 2

end Libp2p.OnTopicParams.ARM64
