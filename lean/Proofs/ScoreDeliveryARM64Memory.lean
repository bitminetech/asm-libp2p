import Proofs.ScoreDeliveryARM64Found
import Proofs.ScoreDeliveryARM64Min
namespace Libp2p.ScoreDelivery.ARM64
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




theorem widen {P Q : Word → Prop} (h : Stable P m n) (sub : ∀ a, P a → Q a) : Stable Q m n :=
  ⟨h.1,h.2.1,h.2.2.1,fun a ha => h.2.2.2 a (fun hp => ha (sub a hp))⟩

theorem thenWrite {P : Word → Prop} {o : Memory} (h : Stable P m n) (g : Stable P n o) : Stable P m o :=
  ⟨fun a => (g.1 a).trans (h.1 a),fun a k ha => g.2.1 _ _ (h.2.1 a k ha),
    fun a k => (g.2.2.1 a k).trans (h.2.2.1 a k),
    fun a ha => (g.2.2.2 a ha).trans (h.2.2.2 a ha)⟩

theorem loaded (e : CallBoundary b s q) (h : Stable (owned s q) s.mem n) : HasImage b n :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩


def firstMem (s : State) (q : Request) := firstStep .arm64 Memory.write64 (ptr s) q s.mem
def firstFlags (s : State) (q : Request) := if q.first = 0 then s.fpsr else
  accrue .arm64 raiseBits s.fpsr q.firstCount q.firstCap

theorem firstFrame (q : Request) (s : State) :
    Stable (fun a => q.first ≠ 0 ∧ Contains (cell (ptr s) q+24) 8 a) s.mem (firstMem s q) := by
  unfold firstMem firstStep
  split
  · exact Stable.refl _ _
  rename_i h
  exact (Stable.refl _ _).word (fun _ ha => ⟨h,ha⟩)

theorem firstOwned (s : State) (h : active q) : Stable (owned s q) s.mem (firstMem s q) :=
  widen (firstFrame q s) (fun _ ha => ⟨h,.inl ha⟩)

theorem preserved (s : State) (q : Request) : Stable (owned s q) s.mem (result s q) := by
  unfold result reference
  split
  · rename_i h
    have frame := firstOwned s h
    unfold meshStep
    split
    · rename_i mesh
      exact frame.word (fun _ ha => ⟨h,.inr ⟨mesh,ha⟩⟩)
    exact frame
  exact Stable.refl _ _

theorem meshFields (e : CallBoundary b s q) :
    (firstMem s q).read64 (cell (ptr s) q) = q.membership ∧
    (firstMem s q).read64 (cell (ptr s) q+32) = q.meshCount ∧
    (firstMem s q).read64 (topicSlot (ptr s) q+400) = q.meshCap := by
  obtain ⟨_,_,_,_,_,_,_,_,_,member,_,_,count,cap⟩ := e.fields
  have h := firstFrame q s
  exact ⟨(h.read64 (fun i hi hit => (e.apart _ hit.2).1 ⟨⟨i,hi⟩,rfl⟩)).trans member,
    (h.read64 (fun i hi hit => (e.apart _ hit.2).2.1 ⟨⟨i,hi⟩,rfl⟩)).trans count,
    (h.read64 (fun i hi hit => (e.apart _ hit.2).2.2 ⟨⟨i,hi⟩,rfl⟩)).trans cap⟩

def Kept (s t : State) := retained t = retained s ∧
  (∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → t.readVReg128 i = s.readVReg128 i)

theorem Kept.chain (h : Kept s t) (g : Kept t u) : Kept s u :=
  ⟨g.1.trans h.1, fun i hi => (g.2.1 i hi).trans (h.2.1 i hi),
    fun i a d f => (g.2.2 i a d f).trans (h.2.2 i a d f)⟩

theorem Kept.link (h : Kept s t) : t.readReg64 .lr = s.readReg64 .lr := h.2.1 30 (by decide)

theorem keep (h : ambient t = ambient s)
    (regs : ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) :
    Kept s t := by
  refine ⟨by unfold retained; rw [h],regs,?_⟩
  intro i _ _ _
  have z := congrArg (fun a : State => a.readVReg128 i) h
  exact z

end Libp2p.ScoreDelivery.ARM64
