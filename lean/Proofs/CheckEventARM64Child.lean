import Proofs.CheckEventARM64Jump

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

variable {x : State}

theorem childImage {base : Word} {m n : Memory} (image : CheckAddr.ARM64.HasImage base m)
    (equal : ∀ j : Fin (4 * CheckAddr.ARM64.words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    CheckAddr.ARM64.HasImage base n := by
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






theorem childEntry (e : Boundary c s) (h : Sent c s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) : CheckAddr.ARM64.Entry c.addr t := by
  obtain ⟨span,aligned⟩ := childSpan e.geometry safe

  refine ⟨childImage e.child (fun j => h.same.cells _ (fun hw => e.childApart _ hw ⟨j.val,j.isLt,rfl⟩)),
    h.active,h.pc,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.ptr];exact span
  · intro j hj
    unfold CheckAddr.ARM64.field
    rw [h.ptr]
    exact h.same.read _ _ (e.byteReads _ (childByte safe j hj))
  · simp [CheckAddr.ARM64.field,h.ptr,CheckAddr.familyOffset]
    exact h.same.read _ _ (e.reads _ (.inr (childRead safe).1))
  · simp [CheckAddr.ARM64.field,h.ptr,CheckAddr.portOffset,BitVec.add_assoc]
    exact h.same.read _ _ (e.reads _ (.inr (childRead safe).2))
  · rw [h.ptr];exact aligned
  · intro j
    rw [h.link,Call.resume,Call.addr,BitVec.add_assoc]
    intro eq
    have q := congrArg BitVec.toNat ((BitVec.add_right_inj c.base).mp eq)
    have hj : j.val < 10 := j.isLt
    simp [BitVec.toNat_add] at q
    omega
  · rw [h.sp];exact e.aligned

theorem childStatus (e : Boundary c s) (h : Sent c s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) (seen : Seen c.a.q .address) :
    CheckAddr.ARM64.referenceStatus t = CheckAddr.status (c.a.q.event 24) (c.a.q.event 32) := by
  have inputs := preserve e h.same
  simp only [CheckAddr.ARM64.referenceStatus, CheckAddr.ARM64.familyWord,CheckAddr.ARM64.portWord,CheckAddr.ARM64.field,h.ptr,
    CheckAddr.familyOffset,CheckAddr.portOffset,BitVec.add_assoc]
  congr 1
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact inputs.family seen safe
  · exact inputs.port seen safe

end Libp2p.CheckEvent.ARM64
