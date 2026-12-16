import Proofs.ConnNewRISCV64Reads
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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




theorem installBuffer (e : Boundary c p s) (l41 : Live c p s t 41)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state)
    (arg : t.regs.get? .x11 = some c.request) (row : t.regs.get? .x13 = some (slot c.q))
    (rxVal : t.regs.get? .x14 = some (rx c.q)) (nz : slot c.q ≠ 0) :
    ∃ u, SegmentAt c t (install c) u ∧ Live c p s u 43 ∧
      u.mem = (storeWord p t (c.row+128) (rx c.q)).mem ∧ u.regs.get? .x2 = some c.frame ∧
      u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧
      u.regs.get? .x13 = some (slot c.q) := by
  let m41 := t
  have lhs41 : m41.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m41,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,row,rxVal,sp,arg]
  have rhs41 : m41.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m41,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,row,rxVal,sp,arg]
  have ex41 := Observed.RISCV64.execute_add (prepared c.base 41 m41) _ (.Regidx 13) (.Regidx 10) (.Regidx 15) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs41)) (reg13 _ _ ((prepare_read (by decide)).trans rhs41)) (put15 _ _)
  let m42 := advanceRegister c.base 41 m41 .x15 (c.row)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x15 (c.row) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have ptr42 : m42.regs.get? .x15 = some (c.row) := by
    simp (disch := decide) only [m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,row,rxVal,sp,arg]
  have val42 : m42.regs.get? .x14 = some (rx c.q) := by
    simp (disch := decide) only [m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,row,rxVal,sp,arg]
  let m43 := storeAdvanced p c.base 42 m42 (c.row+128) (rx c.q)
  obtain ⟨h42,l43⟩ := l42.store (j:=43) (word:=rx c.q) (ptr:=c.row) (a:=c.row+128) e
    (.Regidx 14) (.Regidx 15) 128 rfl (rowW e nz 128 rfl (by decide)) (alignWrite e (rowW e nz 128 rfl (by decide))) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr42))
    (reg14 _ _ ((prepare_read (by decide)).trans val42)) rfl
  have r42 : Recorded c (event c.base 42 (some (c.row+128,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x15).map (fun y => (y + (128#64),8))) = _
    rw [ptr42]; rfl
  refine ⟨m43,r41 (r42 (.done _)),l43,rfl,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m43,m42,m41,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,state,row,rxVal,sp,arg]

end Libp2p.ConnNew.RISCV64
