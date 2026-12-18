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


theorem stepCheck (e : Boundary c p s) (value : loadWord p m (c.frame+72) = peer c.q) (l10 : Live c p s t 10) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (checkPath c) u ∧ Live c p s u (if peer c.q = 0#64 then 68 else 12) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x14 = some (peer c.q) := by
  let m10 := t
  have ptr10 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok10 : c.readable (c.frame+72) 8 := ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  have read10 : loadWord p m10 (c.frame+72) = peer c.q := by
    rw [sameRead p (show m10.mem = (m).mem from mem)]
    exact value
  let m11 := advanceRegister c.base 10 m10 .x14 (peer c.q)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+72) (word:=peer c.q) e
    (.Regidx 2) (.Regidx 14) 72 .x14 id rfl ok10 (alignRead e ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr10))
    read10 put14 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+72,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr10]; rfl
  have bl : m11.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m12 := go c.base 11 68 m11 (peer c.q = 0#64)
  obtain ⟨h11,l12⟩ := l11.choose (j:=68) (k:=12) e rfl (peer c.q = 0#64) (branch11 e l11 bl)
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  refine ⟨m12,r10 (r11 (.done _)),l12,(go_mem _ 11 68 m11 (peer c.q = 0#64)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m12,m11,m10,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
