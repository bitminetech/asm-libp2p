import Proofs.ScoreMeshLeaveARM64Segments
import Proofs.ScoreDeliveryARM64Memory
import Proofs.ShuffleARM64Test
namespace Libp2p.ScoreMeshLeave.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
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
open VarintLength.ARM64 (compareFlags compare_carry)

theorem shortTime (a b : Word) :
    ConditionHolds .LS (AddWithCarry64 a (~~~b) true).2 = decide (a ≤ b) := by
  change (!( (compareFlags a b).c && !(compareFlags a b).z)) = _
  rw [compare_carry,ShellSize.ARM64.compare_zero]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.le_def]
  have eq : a = b ↔ a.toNat = b.toNat := ⟨fun h => by rw [h],BitVec.eq_of_toNat_eq⟩
  rw [eq]
  omega

theorem frame (s : State) (q : Request) : Stable (owned s q) s.mem (result s q) := by
  unfold result applyUpdate
  split
  · rename_i h
    exact (Stable.refl _ _).word (fun _ ha => ⟨h,ha⟩)
  · exact Stable.refl _ _

theorem afterStore (e : CallBoundary b s q) (h : charge .arm64 q) (v : Word) :
    HasImage b (s.mem.write64 (s.readReg64 .x0+40) v) := by
  have stable : Stable (owned s q) s.mem (s.mem.write64 (s.readReg64 .x0+40) v) :=
    (Stable.refl _ _).word (fun _ ha => ⟨h,ha⟩)
  exact image_transport e.code fun j => stable.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

end Libp2p.ScoreMeshLeave.ARM64
