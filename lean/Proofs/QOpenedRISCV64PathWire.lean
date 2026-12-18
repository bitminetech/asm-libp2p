import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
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


theorem stepWire (e : Boundary c p s) (value : loadWord p m (c.frame+40) = c.q.wire) (l54 : Live c p s t 54) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state)) :
    ∃ u, Segment c.base c.caller t (wirePath c) u ∧ Live c p s u (if c.q.wire = 0#64 then 76 else 56) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) ∧ u.regs.get? .x14 = some (c.q.wire) := by
  let m54 := t
  have ptr54 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  have ok54 : c.readable (c.frame+40) 8 := ⟨rfl,.inl (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))⟩
  have read54 : loadWord p m54 (c.frame+40) = c.q.wire := by
    rw [sameRead p (show m54.mem = (m).mem from mem)]
    exact value
  let m55 := advanceRegister c.base 54 m54 .x14 (c.q.wire)
  obtain ⟨h54,l55⟩ := l54.load (j:=55) (ptr:=c.frame) (a:=c.frame+40) (word:=c.q.wire) e
    (.Regidx 2) (.Regidx 14) 40 .x14 id rfl ok54 (alignRead e ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr54))
    read54 put14 rfl (by decide) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+40,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr54]; rfl
  have bl : m55.regs.get? .x14 = some (c.q.wire) := by
    simp (disch := decide) only [m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  let m56 := go c.base 55 76 m55 (c.q.wire = 0#64)
  obtain ⟨h55,l56⟩ := l55.choose (j:=76) (k:=56) e rfl (c.q.wire = 0#64) (branch55 e l55 bl)
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  refine ⟨m56,r54 (r55 (.done _)),l56,(go_mem _ 55 76 m55 (c.q.wire = 0#64)).trans mem,?_,?_,?_⟩
  · simp (disch := decide) only [m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m56,m55,m54,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
