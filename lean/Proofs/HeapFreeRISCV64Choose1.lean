import Proofs.HeapFreeRISCV64Loop
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem checkChoose1 (e : Boundary c p s) (l37 : Live c p s t 37)
    {k : Block} (h : Loop c k t) (fit : k.InHeap c.q) (hdr : Header c.q k.buddy)
    (bd : t.regs.get? .x5 = some (word k.buddy))
    (cond : k.pos ≤ k.buddy) :
    ∃ u, Segment c.base c.caller t (choose c k) u ∧ Live c p s u 39 ∧
      Fixed c k u ∧ u.regs.get? .x13 = some (word k.parent.pos) ∧ u.mem = t.mem := by
  have cap := capacity e.valid
  unfold Header at hdr
  have lim := fit.2.2.2.1
  have bp := exactWord (show k.buddy < 2^64 by omega)
  have pp := exactWord (show k.pos < 2^64 by omega)
  have cmp : (word k.pos).toNat ≤ (word k.buddy).toNat := by rwa [pp,bp]
  have low : k.parent.pos = k.pos := Nat.min_eq_left cond
  have ex37 := branch37 e l37 bd h.pos
  simp only [if_pos (cmp)] at ex37
  let t39 := redirect c.base 37 39 t
  obtain ⟨h37,l39⟩ := l37.taken (j := 39) e ex37
  have edge37 : Recorded c (event c.base 37) t t39 := h37.recorded rfl
  have r39_11 : t39.regs.get? .x11 = some (flag) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.mask
  have r39_12 : t39.regs.get? .x12 = some (c.state+word c.q.start) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.heap
  have r39_13 : t39.regs.get? .x13 = some (word k.pos) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.pos
  have r39_14 : t39.regs.get? .x14 = some (word k.size) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.size
  have r39_15 : t39.regs.get? .x15 = some (word c.q.capacity) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.cap
  have r39_16 : t39.regs.get? .x16 = some (word k.order) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.order
  have r39_17 : t39.regs.get? .x17 = some (c.state+word (head k.order)) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.list
  have r39_30 : t39.regs.get? .x30 = some (nilLink) := (redirected _ _ _ _ _ (by decide) (by decide)).trans h.nil
  refine ⟨t39,?_,l39,?_⟩
  · rw [choose,if_pos cond]
    exact edge37 (.done _)
  rw [low]
  exact ⟨⟨r39_12,r39_14,r39_15,r39_16,r39_17,r39_11,r39_30⟩,r39_13,rfl⟩

end Libp2p.HeapFree.RISCV64
