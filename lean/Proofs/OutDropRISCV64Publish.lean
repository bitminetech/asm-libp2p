import Proofs.OutDropRISCV64Invoke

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

theorem headerSpan (e : Entry c p s) : Span (⟨c.state,8⟩ : Region) c.state 8 := by
  have fit : c.state.toNat + (8 + capacity) ≤ 2^64 := e.bufferValid
  intro j hj
  exact region_contains_offset ⟨c.state,8⟩ (by change c.state.toNat + 8 ≤ 2^64; omega) j hj

theorem publishOutside (e : Entry c p s) (valid : accepts c.length c.count)
    (h : Resumed c p s t) (mem : u.mem = (patchWord t (p.physical c.state) c.amount).mem) :
    Unchanged c p s u := by
  intro a away
  rw [mem, ShellPollSet.RISCV64.patchWord_outside, h.outside a away]
  intro j hj
  rw [← e.contiguous _ (.inl (.inl rfl)) j hj]
  exact away _ (.inr ⟨valid, .inl (headerSpan e j hj)⟩)

theorem published (e : Entry c p s) (valid : accepts c.length c.count)
    (h : Resumed c p s t) (mem : u.mem = (patchWord t (p.physical c.state) c.amount).mem)
    (rc : u.regs.get? .x10 = some 0#64) : Result c p s u := by
  unfold Result status remaining
  unfold accepts at valid
  rw [if_pos valid, if_pos valid]
  refine ⟨rc, ?_, ?_⟩
  · rw [sameView p mem]
    exact MplexHeader.RISCV64.mapped_saved_word p t _ c.amount (e.contiguous _ (.inl (.inl rfl)))
  · intro k hk
    rw [← h.payloadEq k hk]
    let a := c.payload + BitVec.ofNat 64 k
    have away : ∀ j < 8, p.physical a ≠ p.physical c.state + BitVec.ofNat 64 j := by
      intro j hj eq
      rw [← e.contiguous _ (.inl (.inl rfl)) j hj] at eq
      have inside := payloadSpan e k hk
      have same := e.injective c.buffer (by simp) a _ (payloadInside e inside)
        (spanHeader e.bufferValid j hj) eq
      have ge : c.payload.toNat ≤ a.toNat := inside.1
      have lt : (c.state + BitVec.ofNat 64 j).toNat < c.state.toNat + 8 := (headerSpan e j hj).2
      rw [payloadNat e, same] at ge
      omega
    apply congrArg UInt8.ofBitVec
    change (u.mem[(p.physical a).toNat]?).getD 0 = (t.mem[(p.physical a).toNat]?).getD 0
    rw [mem, ShellPollSet.RISCV64.patchWord_outside _ _ _ _ away]

theorem linkPreserved (e : Entry c p s) (h : Resumed c p s t)
    (mem : u.mem = (patchWord t (p.physical c.state) c.amount).mem) :
    mappedBytes (p.view u) (c.slot 9) 8 = c.returnPC := by
  rw [sameView p mem]
  refine (MplexHeader.RISCV64.mapped_outside_word p t _ c.amount (c.slot 9) ?_).trans
    (h.words 9 (by decide))
  intro x hx y hy
  rw [← e.contiguous _ (.inl (.inl rfl)) y hy]
  exact e.frameProtected c.buffer (by simp) _ (slotSpan e.frameValid 9 x hx) _ (spanHeader e.bufferValid y hy)

end Libp2p.OutDrop.RISCV64
