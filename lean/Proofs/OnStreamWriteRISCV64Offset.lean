import Proofs.OnStreamWriteRISCV64Lookup
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

theorem testOffset (e : Boundary c p s) (l8 : Live c p s t 8) (sp : t.regs.get? .x2 = some c.frame)
    (check : CheckMem c p s t) :
    ∃ u, SegmentAt c t (missing c) u ∧ Live c p s u (if word (selected c.q) = 0 then 35 else 10) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x13 = some (word (selected c.q)) := by
  let m8 := t
  have ptr8 : m8.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m8,sp]
  have ok8 : c.readable (c.frame+56) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have read8 : loadWord p m8 (c.frame+56) = word (selected c.q) := by
    exact check.2
  let m9 := advanceRegister c.base 8 m8 .x13 (word (selected c.q))
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.frame) (a:=c.frame+56) (word:=word (selected c.q)) e
    (.Regidx 2) (.Regidx 13) 56 .x13 id rfl ok8 (alignRead e ok8) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put13 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame+56,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr8]; rfl
  have branchVal9 : m9.regs.get? .x13 = some (word (selected c.q)) := by
    simp (disch := decide) only [m9,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m8,sp]
  let m10 := go c.base 9 35 m9 (word (selected c.q) = 0)
  obtain ⟨h9,l10⟩ := l9.choose (j:=35) (k:=10) e rfl (word (selected c.q) = 0)
    (branch9 e l9 branchVal9)
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  refine ⟨m10,r8 (r9 (.done _)),l10,(go_mem _ _ _ _ _).trans rfl,?_,?_⟩
  all_goals simp (disch := decide) only [go_other,m10,m9,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterQueue_other,enterAbort_other,m8,sp]

end Libp2p.OnStreamWrite.RISCV64
