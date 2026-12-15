import Models.OnStreamResetARM64Run
import Proofs.OnStreamResetReference
import Proofs.OnStreamResetARM64Segments
import Proofs.StreamResetARM64Equal

namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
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




open StreamReset.ARM64 (widen thenWrite)

theorem frameAt (s : State) : frame s = bottom s + 48 := by unfold bottom; bv_omega

theorem localWord {a : Word} (s : State) (i : Nat) (h : i+8 ≤ 32)
    (x : Contains (frame s+word i) 8 a) : localBytes s a := by
  rw [frameAt,BitVec.add_assoc] at x
  have eq : 48 + word i = word (48+i) := by simp [word,HeapFree.word,BitVec.ofNat_add]
  rw [eq] at x
  exact subrange (48+i) (by omega) x

theorem firstWord {a : Word} (s : State) (x : Contains (frame s) 8 a) : localBytes s a :=
  localWord s 0 (by decide) (by simpa [word,HeapFree.word] using x)

theorem stack (e : CallBoundary b s q) (i : Nat) (h : i+8 ≤ 32) :
    s.mem.canRead (frame s+word i) 8 = true ∧ s.mem.canWrite (frame s+word i) 8 = true := by
  rw [frameAt,BitVec.add_assoc]
  have eq : 48 + word i = word (48+i) := by simp [word,HeapFree.word,BitVec.ofNat_add]
  rw [eq]
  exact e.stack (48+i) (by omega)

theorem pairStable (s : State) : Stable (localBytes s) s.mem (paired s) :=
  ((Stable.refl _ _).word (fun _ h => firstWord s h)).word (fun _ h => localWord s 8 (by decide) h)

theorem stageStable (s : State) (q : Request) : Stable (localBytes s) s.mem (staged s q) :=
  (pairStable s).word (fun _ h => localWord s 16 (by decide) h)

theorem loaded (e : CallBoundary b s q) (st : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code (fun j => st.2.2.2 _ (fun hx => (e.separate _ hx).1 ⟨j,rfl⟩))

theorem untouched (e : CallBoundary b s q) (st : Stable (localBytes s) s.mem n)
    {i : Nat} (h : i+8 ≤ q.row.extent) : n.read64 (ptr s+word i) = s.mem.read64 (ptr s+word i) :=
  st.read64 (fun j hj z => e.disjoint _ (subrange i h ⟨⟨j,hj⟩,rfl⟩) z)

theorem aligned (e : CallBoundary b s q) : (frame s).toNat % 16 = 0 := by
  have := e.stackAlignment
  unfold frame; bv_omega

end Libp2p.OnStreamReset.ARM64
