import Proofs.MsIsRISCV64Prefix
import Proofs.MsIsRISCV64Branch
import Proofs.ShellRoomRISCV64Steps

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem branch_register {c : Call} {t : Machine} {r : Register} (pc : r ≠ .PC)
    (next : r ≠ .nextPC) : (afterBranch c t).regs.get? r = t.regs.get? r := by
  unfold afterBranch
  split
  · rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next, prepare_read next]
  · rw [read_put_other _ _ _ _ pc, prepare_read next]

theorem branch_memory (c : Call) (t : Machine) : (afterBranch c t).mem = t.mem := by
  unfold afterBranch
  split <;> rfl

theorem headerSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) (off : Nat)
    (fits : off + 8 ≤ 160) : Span c.recordRegion (c.record + BitVec.ofNat 64 off) 8 := by
  intro i hi
  rw [address_offset]
  exact region_contains_offset _ (e.valid c.recordRegion (by simp [Call.protected, Call.inputs])) _
    (show off + i < 160 by omega)

theorem headerAt {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (off : Nat) (fits : off + 8 ≤ 160)
    (memory : t.mem = (patchWord (patchWord s (p.physical (c.slot 8)) c.returnPC) (p.physical c.out) 0).mem) :
    mappedBytes (p.view t) (c.record + BitVec.ofNat 64 off) 8 =
      mappedBytes (p.view s) (c.record + BitVec.ofNat 64 off) 8 := by
  let w := storeAdvanced p c.base 1 s (c.slot 8) c.returnPC
  let u := storeAdvanced p c.base 3 w c.out 0
  have same : p.view t = p.view u := by simp only [Placement.view, memory, u, w]; rfl
  rw [same]
  exact (storeKeepsInput (t := w) (i := 3) e (Or.inr rfl) (by simp [Call.inputs]) (headerSpan e off fits) _).trans
    (storeKeepsInput (t := s) (i := 1) e (slot_permitted c 8) (by simp [Call.inputs]) (headerSpan e off fits) _)

theorem loadHeaders {c : Call} {p : Placement} {s u : Machine} (e : Entry c p s)
    (here : AtSite c p s u 6) (record : u.regs.get? .x10 = some c.record)
    (memory : u.mem = (patchWord (patchWord s (p.physical (c.slot 8)) c.returnPC) (p.physical c.out) 0).mem) :
    ∃ v w x y, ClosedStep c p 6 u v ∧ ClosedStep c p 7 v w ∧ ClosedStep c p 8 w x ∧
      ClosedStep c p 9 x y ∧ AtSite c p s y 10 ∧
      y.regs.get? .x6 = some c.header ∧ y.regs.get? .x7 = some (c.held - c.header) ∧
      y.regs.get? .x28 = some (136#64) ∧
      (∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 →
        y.regs.get? r = u.regs.get? r) ∧ y.mem = u.mem := by
  let v := advanceRegister c.base 6 u .x6 c.header
  let w := advanceRegister c.base 7 v .x7 c.held
  let x := advanceRegister c.base 8 w .x7 (c.held - c.header)
  let y := advanceRegister c.base 9 x .x28 (136#64)
  have scene7 : AtSite c p s v 7 := here.register .x6 c.header rfl rfl
  have scene8 : AtSite c p s w 8 := scene7.register .x7 c.held rfl rfl
  have scene9 : AtSite c p s x 9 := scene8.register .x7 (c.held - c.header) rfl rfl
  have scene10 : AtSite c p s y 10 := scene9.register .x28 (136#64) rfl rfl
  have record7 : v.regs.get? .x10 = some c.record :=
    (unchanged (base := c.base) (i := 6) (s := u) (r := .x6) _ (by decide) (by decide) (by decide)).trans record
  have header8 : w.regs.get? .x6 = some c.header :=
    (unchanged (base := c.base) (i := 7) (s := v) (r := .x7) _ (by decide) (by decide) (by decide)).trans
      (updated (base := c.base) (i := 6) (s := u) _ (by decide))
  have held8 : w.regs.get? .x7 = some c.held := updated (base := c.base) (i := 7) (s := v) _ (by decide)
  refine ⟨v, w, x, y, ?_, ?_, ?_, ?_, scene10, ?_, ?_, ?_, ?_, rfl⟩
  · apply ClosedStep.load e here.stable here.loaded 6 here.pc .x6 c.header id (by decide)
      (.Regidx 10) (.Regidx 6) 16 rfl c.record (c.record + 16) rfl (Or.inr (Or.inr (Or.inr rfl)))
      (QClose.RISCV64.aligned_offset c.record 16 (e.abiAligned c.record (by simp)) (by decide))
      ((headerAt e 16 (by decide) memory).trans e.headerWord)
    · exact ⟨c.recordRegion, by simp [Call.protected, Call.inputs], headerSpan e 16 (by decide)⟩
    · intro m same
      exact read10 m _ (read_prepared (base := c.base) (i := 6) (s := u) same (by decide) record)
    · intro m
      rfl
    · change Observation.mk _ _ ((u.regs.get? .x10).map fun a => (false,a+16#64,8)) = _
      rw [record]
      rfl
  · apply ClosedStep.load e scene7.stable scene7.loaded 7 scene7.pc .x7 c.held id (by decide)
      (.Regidx 10) (.Regidx 7) 8 rfl c.record (c.record + 8) rfl (Or.inr (Or.inr (Or.inl rfl)))
      (QClose.RISCV64.aligned_offset c.record 8 (e.abiAligned c.record (by simp)) (by decide))
      ((headerAt (t := v) e 8 (by decide) memory).trans e.heldWord)
    · exact ⟨c.recordRegion, by simp [Call.protected, Call.inputs], headerSpan e 8 (by decide)⟩
    · intro m same
      exact read10 m _ (read_prepared (base := c.base) (i := 7) (s := v) same (by decide) record7)
    · intro m
      rfl
    · change Observation.mk _ _ ((v.regs.get? .x10).map fun a => (false,a+8#64,8)) = _
      rw [record7]
      rfl
  · apply ClosedStep.writeRegister e scene8.stable scene8.loaded 8 scene8.pc .x7 _ (by decide) rfl
    intro m same
    have readH := read6 m _ (read_prepared (base := c.base) (i := 8) (s := w) same (by decide) header8)
    have known := read_prepared (base := c.base) (i := 8) (s := w) same (by decide) held8
    have readD : (rX_bits (.Regidx 7)).run m = .ok c.held m := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x7 _ known] <;>
        exact run_read m .x7 _ known
    exact ShellRoom.RISCV64.execute_sub m _ (.Regidx 7) (.Regidx 6) (.Regidx 7)
      c.held c.header readD readH rfl
  · apply ClosedStep.writeRegister e scene9.stable scene9.loaded 9 scene9.pc .x28 (136#64) (by decide) rfl
    intro m _
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 28) 136 0 rfl rfl
  · exact (unchanged (base := c.base) (i := 9) (s := x) (r := .x28) _ (by decide) (by decide) (by decide)).trans
      ((unchanged (base := c.base) (i := 8) (s := w) (r := .x7) _ (by decide) (by decide) (by decide)).trans header8)
  · exact (unchanged (base := c.base) (i := 9) (s := x) (r := .x28) _ (by decide) (by decide) (by decide)).trans
      (updated (base := c.base) (i := 8) (s := w) _ (by decide))
  · exact updated (base := c.base) (i := 9) (s := x) _ (by decide)
  · intro r pc next h d lim
    exact (unchanged (base := c.base) (i := 9) (s := x) (r := .x28) _ pc next lim).trans
      ((unchanged (base := c.base) (i := 8) (s := w) (r := .x7) _ pc next d).trans
      ((unchanged (base := c.base) (i := 7) (s := v) (r := .x7) _ pc next d).trans
      (unchanged (base := c.base) (i := 6) (s := u) (r := .x6) _ pc next h)))

end Libp2p.MsIs.RISCV64
