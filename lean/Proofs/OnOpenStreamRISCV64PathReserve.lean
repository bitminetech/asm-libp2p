import Proofs.OnOpenStreamRISCV64Ranges
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepReserve (e : Boundary c p s) (value : loadWord p m (c.frame+56) = allocation c.q) (l36 : Live c p s t 36) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (reservePath c) u ∧ Live c p s u (if allocation c.q = 0#64 then 68 else 38) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x12 = some (allocation c.q) := by
  let m36 := t
  have ptr36 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok36 : c.readable (c.frame+56) 8 := ⟨rfl,.inl (.inl ⟨56,by decide,by decide,rfl⟩ : c.writable (c.frame+56))⟩
  have read36 : loadWord p m36 (c.frame+56) = allocation c.q := by
    rw [sameRead p (show m36.mem = (m).mem from mem)]
    exact value
  let m37 := advanceRegister c.base 36 m36 .x12 (allocation c.q)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+56) (word:=allocation c.q) e
    (.Regidx 2) (.Regidx 12) 56 .x12 id rfl ok36 (alignRead e ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr36))
    read36 put12 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+56,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr36]; rfl
  have bl : m37.regs.get? .x12 = some (allocation c.q) := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m38 := go c.base 37 68 m37 (allocation c.q = 0#64)
  obtain ⟨h37,l38⟩ := l37.choose (j:=68) (k:=38) e rfl (allocation c.q = 0#64) (branch37 e l37 bl)
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  refine ⟨m38,r36 (r37 (.done _)),l38,(go_mem _ 37 68 m37 (allocation c.q = 0#64)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
