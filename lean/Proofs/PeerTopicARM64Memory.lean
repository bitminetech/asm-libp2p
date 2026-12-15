import Proofs.PeerTopicARM64Segments
import Proofs.PeerTopicReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.PeerTopic.ARM64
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

theorem storeStable (hf : fits q) (st : Stable (owned s q) s.mem n)
    {x : Word} (hx : x ∈ headerWords s q) (v : Word) :
    Stable (owned s q) s.mem (Memory.write64 n x v) :=
  st.word fun _ ha => ⟨hf,.inl ⟨x,hx,ha⟩⟩

theorem payloadStable (hf : fits q) (st : Stable (owned s q) s.mem n) {i : Nat} (hi : i < q.n) :
    Stable (owned s q) s.mem (Memory.write8 n (dest (ptr s) q+40+word i) (q.payload i)) := by
  let x := dest (ptr s) q+40+word i
  have inRange : owned s q x := ⟨hf,.inr ⟨i,hi,rfl⟩⟩
  refine ⟨fun a => by simp only [write8_perm,st.1],
    fun a k ha => PeerEvict.ARM64.writeByteReadable n x _ (st.2.1 a k ha),
    fun a k => by simp only [Memory.canWrite,write8_allPerm]; exact st.2.2.1 a k,?_⟩
  intro a ha
  exact (PeerEvict.ARM64.cellByteWrite _ _ _ _ (show a ≠ x from fun eq => ha (eq.symm ▸ inRange))).trans (st.2.2.2 a ha)

theorem sourceByte (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) {i : Nat} (hi : i < q.n) :
    n.read8 ((arg s)+32+word i) = q.payload i := by
  have len := e.valid.name
  have outside : ¬owned s q ((arg s)+32+word i) := by
    intro hit
    apply (e.borrowed _ hit).1
    exact ⟨⟨32+i,by omega⟩,by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl⟩
  exact (st.read8 _ outside).trans (e.payload i hi)

theorem startStable (hf : fits q) :
    Stable (owned s q) s.mem (header Memory.write64 (ptr s) q s.mem) := by
  unfold header
  repeat' (apply storeStable hf _ (by simp [headerWords]))
  exact initial s q

theorem fillStable (hf : fits q) (st : Stable (owned s q) s.mem n)
    (i len : Nat) (bound : i + len = q.n) :
    Stable (owned s q) s.mem (fill q Memory.write8 (dest (ptr s) q+40) i n len) := by
  induction len generalizing i n with
  | zero => exact st
  | succ j ih =>
    rw [fill]
    exact ih (payloadStable hf st (by omega)) (i+1) (by omega)

theorem stableResult (s : State) (q : Request) :
    Stable (owned s q) s.mem (result s q) := by
  unfold result reference
  split
  · rename_i hf
    exact fillStable hf (startStable hf) 0 q.n (by omega)
  · exact initial s q

end Libp2p.PeerTopic.ARM64
