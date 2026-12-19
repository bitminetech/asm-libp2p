import Proofs.PeerDownSource
import Models.Copy

namespace Libp2p.PeerDown

variable {a : Args}

theorem decodeJob (g : Geometry a) : (jobWords a).toJob = a.q.job := by
  have fits : a.q.id.length < 2^64 := by have := g.idFits;omega
  simp only [jobWords,Copy.WordJob.toJob,Request.job,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  rfl

theorem jobPlan (g : Geometry a) :
    Copy.wordPlan (jobWords a) a.source a.target =
      (0, some (a.source,a.target,word a.q.id.length)) := by
  have fits : a.q.id.length < 2^64 := by have := g.idFits;omega
  have room : Copy.machineRoom 0#64 (word a.q.id.length) 48#64 = true := by
    simp [Copy.machineRoom, word, Nat.mod_eq_of_lt fits,g.idFits]
  simp [jobWords,Copy.wordPlan,room]

theorem jobResult (g : Geometry a) (m : Copy.Memory) :
    Copy.runJob m a.q.job a.source.toNat a.target.toNat =
      (0, Copy.reference m a.source.toNat a.target.toNat a.q.id.length) := by
  simp [Copy.runJob,Copy.resolve,Request.job,Copy.withinExtent,g.idFits]

theorem sourceBound (g : Geometry a) : a.source.toNat + 48 ≤ 2^64 := by
  have base : a.state.toNat + a.q.departure.extent ≤ 2^64 := g.gossip.promiseLayout.stateSpan
  have := g.peerFits
  change (a.peer + word 24).toNat + 48 ≤ 2^64
  simp only [Args.peer,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem destinationBound (g : Geometry a) (room : ShellEvent.Fits a.q.action) :
    a.target.toNat + 48 ≤ 2^64 := by
  have base := g.actionFits
  change 80 ≤ a.q.extent - (24+a.q.written) at room
  change (a.actions + word (24+a.q.written) + word 32).toNat + 48 ≤ 2^64
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem withinCover {x y : Word} {n : Nat} (h : Copy.Within x.toNat n y.toNat) :
    covers x n y := by
  unfold Copy.Within at h
  refine ⟨y.toNat-x.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,GossipPeerDown.word,BitVec.toNat_ofNat]
  omega

theorem deliver {old new : Word → BitVec 8} (g : Geometry a) (room : ShellEvent.Fits a.q.action)
    (input : Identity a old) (result : CopyView a old new) : Delivered a new := by
  intro i hi
  have ht := destinationBound g room
  have hn := g.idFits
  have offset : (a.target+word i).toNat = a.target.toNat + i := by
    rw [BitVec.toNat_add,word,BitVec.toNat_ofNat];omega
  rw [result,offset,if_pos (by unfold Copy.Within;omega), Nat.add_sub_cancel_left,word,
    BitVec.ofNat_add,BitVec.ofNat_toNat]
  exact input i hi

theorem copyView {old new : Word → BitVec 8} {m : Copy.Memory} (g : Geometry a)
    (source : ∀ x, x < 2^64 → m x = UInt8.ofBitVec (old (word x)))
    (shadow : ∀ x : Word, UInt8.ofBitVec (new x) =
      (Copy.runJob m a.q.job a.source.toNat a.target.toNat).2 x.toNat) : CopyView a old new := by
  intro x
  have hit := shadow x
  simp only [jobResult g,Copy.reference] at hit
  have hb := sourceBound g
  have hn := g.idFits
  split
  · rename_i inside
    rw [if_pos inside,source _ (by unfold Copy.Within at inside;omega)] at hit
    exact congrArg UInt8.toBitVec hit
  · rename_i outside
    rw [if_neg outside,source _ x.isLt,word,BitVec.ofNat_toNat] at hit
    exact congrArg UInt8.toBitVec hit

end Libp2p.PeerDown
