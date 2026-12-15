import Proofs.QuicConfigARM64Segments
import Proofs.QuicConfigReference
import Proofs.PeerEvictARM64Memory
namespace Libp2p.QuicConfig.ARM64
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


def stage (s : State) (q : Request) (j : Nat) :=
  fill Memory.write64 (arg s) q s.mem j

theorem stable (s : State) (q : Request) (j : Nat) (hj : j ≤ 24) :
    Stable (owned s q) s.mem (stage s q j) := by
  induction j with
  | zero => exact initial s q
  | succ j ih =>
    unfold stage
    rw [fill]
    apply (ih (by omega)).word
    intro a h
    exact subrange (8*j) (by omega) h

theorem stageInput (e : CallBoundary b s q) (j : Nat) (hj : j ≤ 24) (i : Nat)
    (hi : i % 8 = 0) (span : i < 776) :
    (stage s q j).read64 ((ptr s) + word i) = q i := by
  have h := stable s q j hj
  have fit : i+8 ≤ 776 := by omega
  refine Eq.trans ?_ (e.fields i hi span)

  apply h.read64
  intro l hl
  apply e.buffers
  exact subrange i fit (n:=8) ⟨⟨l,hl⟩,rfl⟩

theorem half (x : Word) : evalBitfield .W64 .UBFM x x 1 63 = x >>> (1 : Nat) := rfl

end Libp2p.QuicConfig.ARM64
