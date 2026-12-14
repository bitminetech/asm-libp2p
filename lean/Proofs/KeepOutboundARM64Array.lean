import Proofs.KeepOutboundARM64Ranges

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)

theorem write32_outside (m : Memory) (p a : Address) (v : Peer)
    (apart : ∀ j : Fin 4, a ≠ p + BitVec.ofNat 64 j.val) :
    (m.write32 p v).cells a = m.cells a := by
  have h0 : a ≠ p + 0#64 := apart 0
  have h1 : a ≠ p + 1#64 := apart 1
  have h2 : a ≠ p + 2#64 := apart 2
  have h3 : a ≠ p + 3#64 := apart 3
  simp only [BitVec.add_zero] at h0
  simp [Memory.write32, Memory.write8, h0, h1, h2, h3]

theorem read32_updated (m : Memory) (p : Address) (v : Peer) :
    (m.write32 p v).read32 p = v := by
  simp [Memory.write32, Memory.write8, Memory.read32, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem Frame.listWrite (h : Frame c s m) (e : Entry c s)
    {k : Nat} (hk : k < c.input.peers.length) (v : Peer) :
    Frame c s (m.write32 (c.cell k) v) := by
  have outside (a) (ha : ¬ListByte c a) :=
    write32_outside m (c.cell k) a v (fun j eq => ha (listByte hk ⟨_,j.isLt,eq⟩))
  refine ⟨keep_code h.image ?_ ?_, ?_, ?_, ?_, ?_⟩
  · intro a _
    simp only [Memory.write32, write8_perm]
  · intro a code
    unfold Memory.read8
    rw [outside a (fun ha => (e.arrayApart a (inArray e ha)).2 code)]
  · intro a hs hl
    exact (outside a hl).trans (h.outside a hs hl)
  · intro a
    simp only [Memory.write32, write8_perm, h.perms a]
  · intro a n ha
    unfold Memory.write32
    iterate 4 apply MplexHeader.ARM64.Memory.write8_canRead
    exact h.readable a n ha
  · intro a n ha
    simpa only [Memory.write32, Memory.canWrite, write8_allPerm] using h.writable a n ha

theorem Contents.set {ps : List Peer} (h : Contents c m ps) (e : Entry c s)
    {k : Nat} (hk : k < c.input.peers.length) (v : Peer)
    (len : ps.length = c.input.peers.length) :
    Contents c (m.write32 (c.cell k) v) (ps.set k v) := by
  intro i w hi
  rw [List.getElem?_set] at hi
  by_cases eq : k = i
  · subst i
    have lt : k < ps.length := len.symm ▸ hk
    simp [lt] at hi
    rw [read32_updated,hi]
  · simp [eq] at hi
    have ilt : i < c.input.peers.length := len ▸ (List.getElem?_eq_some_iff.mp hi).choose
    rw [← h i w hi]
    apply Agree.read32
    rintro a ⟨j,hj,rfl⟩
    exact write32_outside _ _ _ _ (cellApart e ilt hk (Ne.symm eq) ⟨j,hj⟩)

end Libp2p.KeepOutbound.ARM64
