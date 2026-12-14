import Proofs.PeerFindX86_64Entry

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open MplexHeader (Disjoint)
open ByteEquality.X86_64 (leftRegion rightRegion snapshot)

variable {base sp left right : Val} {s : Cpu} {x y : Val}

theorem Ready.regions (r : Ready base sp left right x y s) :
    leftRegion s = ⟨left,48⟩ ∧ rightRegion s = ⟨right,48⟩ := by
  unfold leftRegion rightRegion
  rw [r.lhs, r.rhs, r.data.job.1]
  exact ⟨rfl,rfl⟩

theorem Ready.entry (r : Ready base sp left right x y s) (h : StackLayout base sp)
    (places : CodeAddresses base) (a : IDLayout sp left) (b : IDLayout sp right) :
    ByteComparison.X86_64.Entry (compareAt base) s := by
  refine ⟨?_, r.live, r.loaded.comparison, places.sites, places.inner,
    ?_, ?_, ?_, r.leafEntry h places a b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r.pc]
    exact (BitVec.add_zero _).symm
  · rw [r.link]; exact places.resumePC
  · rw [r.link]; exact places.external
  · rw [r.link]; exact places.externalLeaf
  · rw [r.job]; exact h.descriptorFit
  · rw [r.stack]; exact h.callerFit
  · rw [r.slot]; exact h.leafCode.comparison
  · rw [r.slot,r.job]; exact h.slotJob
  · rw [r.slot,r.lhs,r.regions.1]; exact a.slot
  · rw [r.slot,r.rhs,r.regions.2]; exact b.slot
  · rw [r.slot,r.stack]; exact h.slotCaller
  · rw [r.output]; exact h.outputCode.comparison
  · rw [r.output,r.stack]; exact h.outReturn

theorem lengthNat (id : PeerID) : (idLength id).toNat = id.length := by
  have hi := id.lengthFits
  unfold idExtent at hi
  rw [idLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Ready.value {l q : PeerID}
    (r : Ready base sp left right (idLength l) (idLength q) s)
    (lhs : snapshot s.mem ⟨left,48⟩ = l.bytes) (rhs : snapshot s.mem ⟨right,48⟩ = q.bytes) :
    ByteComparison.X86_64.outcome s = some (equalID l q) := by
  have job : ByteComparison.X86_64.job s =
      (⟨⟨48,0,48,0,l.length⟩, q.length⟩ : ByteComparison.Job) := by
    unfold ByteComparison.X86_64.job
    rw [r.data.job.1, r.data.job.2]
    simp [ByteEquality.X86_64.Descriptor.toJob, lengthNat]
  have snapshotJob {j : ByteComparison.Job} {a b : ByteArray}
      (ha : a.size = j.leftExtent) (hb : b.size = j.rightExtent)
      (hj : j = ⟨⟨48,0,48,0,l.length⟩, q.length⟩)
      (h1 : a = l.bytes) (h2 : b = q.bytes) :
      ByteComparison.evaluate j a b ha hb = some (equalID l q) := by
    subst j a b
    exact comparator l q
  have hl : snapshot s.mem (leftRegion s) = l.bytes := by rw [r.regions.1, lhs]
  have hr : snapshot s.mem (rightRegion s) = q.bytes := by rw [r.regions.2, rhs]
  exact snapshotJob (ByteEquality.X86_64.snapshot_size _ _)
    (ByteEquality.X86_64.snapshot_size _ _) job hl hr

#print axioms Ready.entry
#print axioms Ready.value

end Libp2p.PeerFind.X86_64
