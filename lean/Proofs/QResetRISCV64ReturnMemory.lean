import Proofs.QResetRISCV64Invoke

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchWord patchWord_mem_congr)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

attribute [local irreducible] patchWord

theorem Snapshot.congr {p : Mapping} {s t : Machine} {a : Address} (h : s.mem = t.mem) :
    Snapshot p s a = Snapshot p t a := by
  simp only [Snapshot, Discv5.RISCV64.LinuxRAM.Placement.view, h]

theorem word_state_frame {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    {a : Address} {off : Nat} (word : c.recordWord a) (within : off + 8 ≤ 48) (value : Address) :
    mappedBytes (p.view (patchWord t (p.physical a) value)) (c.slot off) 8 =
      mappedBytes (p.view t) (c.slot off) 8 :=
  b.unchanged (.inr word) value (fun i hi j hj =>
    b.frameState _ (slotSpan b.frameValid off within i hi) _ (recordSpan b.layout b.stateValid word j hj))

theorem reserved_frame {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) (off : Nat)
    (range : off + 8 ≤ 48) (sep : off + 8 ≤ 16 ∨ 24 ≤ off) :
    Snapshot p (reserved c p s) (c.slot off) = Snapshot p (stackWrites c p s) (c.slot off) := by
  by_cases fits : c.request.fits
  · have enough : c.offer.request.enough := (reservation_fits _ b.layout).2 fits
    have count : c.recordWord (c.queue 16) := ⟨fits, .inl rfl⟩
    have last : c.recordWord (c.queue (reservation c.request).last) := ⟨fits, .inr ⟨3, rfl⟩⟩
    have start : c.recordWord (c.queue (reservation c.request).offset) := ⟨fits, .inr ⟨0, by simp⟩⟩
    have tag : c.recordWord (c.queue ((reservation c.request).offset + 8)) := ⟨fits, .inr ⟨1, rfl⟩⟩
    simp only [Snapshot, reserved, QEvent.RISCV64.resultState, QEvent.reference, if_pos enough]
    change mappedBytes (p.view (patchWord (patchWord (patchWord (patchWord (patchWord
      (stackWrites c p s) (p.physical (c.queue 16)) _) (p.physical (c.queue (reservation c.request).last)) _)
      (p.physical (c.queue (reservation c.request).offset)) _) (p.physical (c.queue ((reservation c.request).offset + 8))) _)
      (p.physical (c.slot 16)) _)) (c.slot off) 8 = _
    rw [frame_other_word b range (other := 16) (by decide) sep (.inl ⟨2, rfl⟩),
      word_state_frame b tag range, word_state_frame b start range, word_state_frame b last range,
      word_state_frame b count range]
  · have enough : ¬ c.offer.request.enough := fun h => fits ((reservation_fits _ b.layout).mp h)
    simp [reserved, QEvent.RISCV64.resultState, QEvent.reference, enough]

theorem reserved_offset {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    (fits : c.request.fits) : Snapshot p (reserved c p s) (c.slot 16) = BitVec.ofNat 64 (reservation c.request).offset := by
  have enough : c.offer.request.enough := (reservation_fits _ b.layout).2 fits
  simp only [reserved, QEvent.RISCV64.resultState, QEvent.reference, if_pos enough]
  exact written_word b (.inl ⟨2, rfl⟩) _

theorem complete {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    (mem : t.mem = (reserved c p s).mem) (fit : c.request.fits) :
    (patchWord t (p.physical (c.queue ((reservation c.request).offset + 16))) c.request.stream).mem =
      (result c p s).mem := by
  have enough : c.offer.request.enough := (reservation_fits _ b.layout).2 fit
  apply (patchWord_mem_congr _ _ _ _ mem).trans
  simp only [reserved, QEvent.RISCV64.resultState, QEvent.reference, if_pos enough]
  simp only [result, reference, if_pos fit, Call.offer, Call.queue, QEvent.RISCV64.Call.atState,
    QEvent.Reservation.offset, reservation, QEvent.Reservation.last,
    QEvent.Reservation.newCount, size]
  rfl

theorem no_result {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    (fit : ¬ c.request.fits) : (reserved c p s).mem = (result c p s).mem := by
  have enough : ¬ c.offer.request.enough := fun h => fit ((reservation_fits _ b.layout).mp h)
  simp [reserved, QEvent.RISCV64.resultState, QEvent.reference, enough, result, reference, fit]

theorem saved_link {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Snapshot p (reserved c p s) (c.slot 40) = c.returnPC := by
  rw [reserved_frame b 40 (by decide) (.inr (by decide))]
  simp only [Snapshot, stackWrites]
  rw [frame_other_word b (off := 40) (other := 8) (by decide) (by decide) (.inr (by decide)) (.inl ⟨1, rfl⟩),
    frame_other_word b (off := 40) (other := 0) (by decide) (by decide) (.inr (by decide)) (.inl ⟨0, rfl⟩),
    frame_other_word b (off := 40) (other := 32) (by decide) (by decide) (.inr (by decide)) (.inl ⟨4, rfl⟩),
    frame_other_word b (off := 40) (other := 24) (by decide) (by decide) (.inr (by decide)) (.inl ⟨3, rfl⟩)]
  exact written_word b (.inl ⟨5, rfl⟩) _

theorem saved_queue {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Snapshot p (reserved c p s) (c.slot 24) = c.events := by
  rw [reserved_frame b 24 (by decide) (.inr (by decide))]
  simp only [Snapshot, stackWrites]
  rw [frame_other_word b (off := 24) (other := 8) (by decide) (by decide) (.inr (by decide)) (.inl ⟨1, rfl⟩),
    frame_other_word b (off := 24) (other := 0) (by decide) (by decide) (.inr (by decide)) (.inl ⟨0, rfl⟩),
    frame_other_word b (off := 24) (other := 32) (by decide) (by decide) (.inl (by decide)) (.inl ⟨4, rfl⟩)]
  exact written_word b (.inl ⟨3, rfl⟩) _

theorem saved_stream {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Snapshot p (reserved c p s) (c.slot 32) = c.request.stream := by
  rw [reserved_frame b 32 (by decide) (.inr (by decide))]
  simp only [Snapshot, stackWrites]
  rw [frame_other_word b (off := 32) (other := 8) (by decide) (by decide) (.inr (by decide)) (.inl ⟨1, rfl⟩),
    frame_other_word b (off := 32) (other := 0) (by decide) (by decide) (.inr (by decide)) (.inl ⟨0, rfl⟩)]
  exact written_word b (.inl ⟨4, rfl⟩) _

theorem reserved_loaded {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Loaded c p (reserved c p s) := by
  have initial : Loaded c p s := ⟨b.wrapper, b.callee⟩
  have stack : Loaded c p (stackWrites c p s) :=
    b.patchLoaded (b.patchLoaded (b.patchLoaded (b.patchLoaded (b.patchLoaded initial
      (.inl ⟨5, rfl⟩) c.returnPC) (.inl ⟨3, rfl⟩) c.events) (.inl ⟨4, rfl⟩) c.request.stream)
      (.inl ⟨0, rfl⟩) kind) (.inl ⟨1, rfl⟩) (BitVec.ofNat 64 size)
  by_cases fits : c.request.fits
  · have enough : c.offer.request.enough := (reservation_fits _ b.layout).mpr fits
    simp only [reserved, QEvent.RISCV64.resultState, QEvent.reference, if_pos enough]
    apply b.patchLoaded
    · apply b.patchLoaded
      · apply b.patchLoaded
        · apply b.patchLoaded
          · exact b.patchLoaded stack (b.leafWritable enough .count) _
          · exact b.leafWritable enough .last
        · exact b.leafWritable enough .size
      · exact b.leafWritable enough .kind
    · exact b.leafWritable enough .output
  · have enough : ¬ c.offer.request.enough := fun h => fits ((reservation_fits _ b.layout).mp h)
    simp only [reserved, QEvent.RISCV64.resultState, QEvent.reference, if_neg enough]
    exact stack

theorem final_link_word {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    Snapshot p (result c p s) (c.slot 40) = c.returnPC := by
  by_cases fits : c.request.fits
  · have changeMem := complete (t := reserved c p s) b rfl fits
    have fit : c.recordWord (c.queue ((reservation c.request).offset + 16)) := ⟨fits, .inr ⟨2, rfl⟩⟩
    have word := word_state_frame (t := reserved c p s) b (off := 40) fit (by decide) c.request.stream
    exact (Snapshot.congr changeMem.symm).trans (word.trans (saved_link b))
  · exact (Snapshot.congr (no_result b fits).symm).trans (saved_link b)

end Libp2p.QReset.RISCV64
