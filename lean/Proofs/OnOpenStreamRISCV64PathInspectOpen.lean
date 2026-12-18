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


theorem stepInspectOpen (e : Boundary c p s) (value : loadWord p m (c.frame+112) = opened c.q) (l66 : Live c p s t 66) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (inspectOpenPath c) u ∧ Live c p s u (if opened c.q ≠ 0#64 then 87 else 68) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m66 := t
  have ptr66 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok66 : c.readable (c.frame+112) 8 := ⟨rfl,.inl (.inl ⟨112,by decide,by decide,rfl⟩ : c.writable (c.frame+112))⟩
  have read66 : loadWord p m66 (c.frame+112) = opened c.q := by
    rw [sameRead p (show m66.mem = (m).mem from mem)]
    exact value
  let m67 := advanceRegister c.base 66 m66 .x13 (opened c.q)
  obtain ⟨h66,l67⟩ := l66.load (j:=67) (ptr:=c.frame) (a:=c.frame+112) (word:=opened c.q) e
    (.Regidx 2) (.Regidx 13) 112 .x13 id rfl ok66 (alignRead e ok66) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr66))
    read66 put13 rfl (by decide) rfl
  have r66 : Recorded c (event c.base 66 (some (c.frame+112,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr66]; rfl
  have bl : m67.regs.get? .x13 = some (opened c.q) := by
    simp (disch := decide) only [m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m68 := go c.base 67 87 m67 (opened c.q ≠ 0#64)
  obtain ⟨h67,l68⟩ := l67.choose (j:=87) (k:=68) e rfl (opened c.q ≠ 0#64) (branch67 e l67 bl)
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  refine ⟨m68,r66 (r67 (.done _)),l68,(go_mem _ 67 87 m67 (opened c.q ≠ 0#64)).trans mem,?_⟩
  · simp (disch := decide) only [m68,m67,m66,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
