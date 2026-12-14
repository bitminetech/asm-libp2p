import Proofs.CopyRISCV64Call
import Proofs.OutDropRISCV64Ready

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

def Call.output (c : Call) : Region := ⟨c.payload, c.length - c.count⟩

theorem payloadNat (e : Entry c p s) : c.payload.toNat = c.state.toNat + 8 := by
  have h : c.state.toNat + (8 + capacity) ≤ 2^64 := e.bufferValid
  rw [Call.payload, BitVec.toNat_add]
  change (c.state.toNat + 8) % 2^64 = _
  exact Nat.mod_eq_of_lt (by unfold capacity at h; omega)

theorem payloadInside (e : Entry c p s) {a : Address} (h : c.payloadRegion.Contains a) :
    c.buffer.Contains a := by
  change c.payload.toNat ≤ a.toNat ∧ a.toNat < c.payload.toNat + capacity at h
  change c.state.toNat ≤ a.toNat ∧ a.toNat < c.state.toNat + (8 + capacity)
  rw [payloadNat e] at h
  omega

theorem outputInside (valid : accepts c.length c.count) {a : Address} (h : c.output.Contains a) :
    c.payloadRegion.Contains a :=
  ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.le_trans (Nat.sub_le _ _) valid.2) _)⟩

theorem outputSpan (valid : accepts c.length c.count) {a : Address} {n : Nat} (h : Span c.output a n) :
    Span c.payloadRegion a n := fun i hi => outputInside valid (h i hi)

theorem Stable.afterCopy (start : Stable p s t) (rest : Copy.RISCV64.Stable p t u) : Stable p s u := by
  apply start.trans
  refine ⟨?_, rest.1.tags, rest.1.effects, rest.1.cycles, rest.1.choices, rest.2⟩
  intro r keep
  exact rest.1.registers r (by cases r <;> first | rfl | contradiction)

theorem copyBoundary (e : Entry c p s) (valid : accepts c.length c.count) (h : Ready c p s t) :
    Copy.RISCV64.Boundary p t (callee c.base) c.copyInputs c.output := by
  refine ⟨fun m hm => ?_, fun m hm a n hw span =>
    e.fetch m (h.stable.afterCopy hm) a n hw (.inr span),
    fun m hm a n hw span => e.read m (h.stable.afterCopy hm) a n hw (.inr span),
    fun m hm a n span => e.unmasked m (h.stable.afterCopy hm) a n (.inr span),
    fun m hm => e.dataProfile m (h.stable.afterCopy hm),
    fun m hm a span aligned => ?_,
    fun m hm a ha => e.writeByte m (h.stable.afterCopy hm) a (outputInside valid ha),
    fun a span => e.contiguous a (.inr (outputSpan valid span)),
    fun a ha => e.ordinary a (.inr (payloadInside e (outputInside valid ha))), ?_, ?_⟩
  · have prof := e.profile m (h.stable.afterCopy hm)
    exact ⟨prof.compressed, prof.noLandingPads⟩
  · have w := e.write m (h.stable.afterCopy hm) a (.inr (outputSpan valid span)) aligned
    exact ⟨w.trans, w.permit, w.data, w.unmasked, w.mstatus, w.user, w.translationMode⟩
  · intro a ha i hi
    apply e.bufferProtected c.copyText (by simp) a (payloadInside e (outputInside valid ha))
    exact region_contains_offset c.copyText e.copyValid i
      (Nat.lt_of_lt_of_le hi (by decide : Copy.RISCV64.image.length ≤ Copy.RISCV64.executableExtent))
  · intro a b ha hb
    exact e.injective c.buffer (by simp) a b (payloadInside e (outputInside valid ha))
      (payloadInside e (outputInside valid hb))

theorem descriptorReads (e : Entry c p s) : Copy.RISCV64.DescriptorReads c.copyInputs (c.slot 0) := by
  intro offset member
  have off : c.slot 0 = c.frameBase := by simp [Call.slot]
  rw [off]
  have small : (sign_extend (m := 64) offset).toNat + 8 ≤ 48 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨⟨⟨c.slot 0,48⟩, by simp [Call.copyInputs], ?_⟩, ?_⟩
  · intro j hj
    have conv (v : Address) : v = BitVec.ofNat 64 v.toNat := by simp
    rw [off, conv (sign_extend (m := 64) offset),
      VarintLength.RISCV64.address_offset]
    have h : c.frameBase.toNat + 80 ≤ 2^64 := e.frameValid
    exact region_contains_offset ⟨c.frameBase,48⟩ (by change c.frameBase.toNat + 48 ≤ 2^64; omega)
      _ (by change _ < 48; omega)
  · rw [← off]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [off]
    · exact slotAligned e 0
    · exact slotAligned e 1
    · exact slotAligned e 2
    · exact slotAligned e 3
    · exact slotAligned e 4
    · exact slotAligned e 5

theorem readJob (h : Ready c p s t) : Copy.RISCV64.readCopyJob p t (c.slot 0) = c.copyJob := by
  unfold Copy.RISCV64.readCopyJob Copy.RISCV64.descriptorWord Call.copyJob
  rw [show c.slot 0 = c.frameBase by simp [Call.slot]]
  have plain (b : BitVec 64) : extend_value false b = b := by
    unfold extend_value sign_extend Sail.BitVec.signExtend
    bv_decide
  simp only [plain]
  congr 1
  · exact h.saved.words 0 (by decide)
  · exact h.saved.words 1 (by decide)
  · exact h.saved.words 2 (by decide)
  · exact h.saved.words 3 (by decide)
  · exact h.saved.words 4 (by decide)
  · exact h.saved.words 5 (by decide)

end Libp2p.OutDrop.RISCV64
