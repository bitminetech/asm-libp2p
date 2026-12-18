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


theorem stepInspect (e : Boundary c p s) (nz : inbound c.q ≠ 0) (val : loadWord p h (c.state + inbound c.q) = c.q.connectionHeader) (l48 : Live c p s t 48) (mem : t.mem = h.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k14 : t.regs.get? .x14 = some (inbound c.q)) :
    ∃ u, Segment c.base c.caller t (inspectPath c) u ∧ Live c p s u (if phase c.q ≠ 6#64 then 65 else 54) ∧
      u.mem = h.mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x10 = some (c.state) := by
  let m48 := t
  have ptr48 : m48.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok48 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read48 : loadWord p m48 (c.frame+16) = c.state := by
    exact keep16 e (t:=m48) (st.same rfl)
  let m49 := advanceRegister c.base 48 m48 .x10 (c.state)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok48 (alignRead e ok48) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr48))
    read48 put10 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+16,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr48]; rfl
  have lhs49 : m49.regs.get? .x14 = some (inbound c.q) := by
    simp (disch := decide) only [m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have rhs49 : m49.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex49 := Observed.RISCV64.execute_add (prepared c.base 49 m49) _ (.Regidx 10) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs49)) (reg10 _ _ ((prepare_read (by decide)).trans rhs49)) (put14 _ _)
  rw [show (inbound c.q) + (c.state) = c.state + inbound c.q from BitVec.add_comm _ _] at ex49
  let m50 := advanceRegister c.base 49 m49 .x14 (c.state + inbound c.q)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x14 (c.state + inbound c.q) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have ptr50 : m50.regs.get? .x14 = some (c.state + inbound c.q) := by
    simp (disch := decide) only [m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have ok50 : c.readable (c.state + inbound c.q) 8 := ⟨rfl,.inl (dataWrite50 e nz)⟩
  have read50 : loadWord p m50 (c.state + inbound c.q) = c.q.connectionHeader := by
    rw [sameRead p (show m50.mem = (h).mem from mem)]
    exact val
  let m51 := advanceRegister c.base 50 m50 .x15 (c.q.connectionHeader)
  obtain ⟨h50,l51⟩ := l50.load (j:=51) (ptr:=c.state + inbound c.q) (a:=c.state + inbound c.q) (word:=c.q.connectionHeader) e
    (.Regidx 14) (.Regidx 15) 0 .x15 id rfl ok50 (alignRead e ok50) (BitVec.add_zero _)
    (reg14 _ _ ((prepare_read (by decide)).trans ptr50))
    read50 put15 rfl (by decide) rfl
  have r50 : Recorded c (event c.base 50 (some (c.state + inbound c.q,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x14).map (fun y => (y + (0#64),8))) = _
    rw [ptr50]; simp
  have src51 : m51.regs.get? .x15 = some (c.q.connectionHeader) := by
    simp (disch := decide) only [m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have ex51 := Slot.RISCV64.execute_srli (prepared c.base 51 m51) _ (.Regidx 15) (.Regidx 15) (c.q.connectionHeader)
    (reg15 _ _ ((prepare_read (by decide)).trans src51)) (put15 _ _)
  let m52 := advanceRegister c.base 51 m51 .x15 ((c.q.connectionHeader) >>> 32)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x15 ((c.q.connectionHeader) >>> 32) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have ex52 := Observed.RISCV64.execute_addi (prepared c.base 52 m52) _ (.Regidx 0) (.Regidx 16) 6 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 52 m52) = .ok 0#64 _ from rfl) (put16 _ _)
  let m53 := advanceRegister c.base 52 m52 .x16 (6#64)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x16 (6#64) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have bl : m53.regs.get? .x15 = some (phase c.q) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  have br : m53.regs.get? .x16 = some (6#64) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  let m54 := go c.base 53 65 m53 (phase c.q ≠ 6#64)
  obtain ⟨h53,l54⟩ := l53.choose (j:=65) (k:=54) e rfl (phase c.q ≠ 6#64) (branch53 e l53 bl br)
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  refine ⟨m54,r48 (r49 (r50 (r51 (r52 (r53 (.done _)))))),l54,(go_mem _ 53 65 m53 (phase c.q ≠ 6#64)).trans mem,?_,?_⟩
  · simp (disch := decide) only [m54,m53,m52,m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m54,m53,m52,m51,m50,m49,m48,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k14,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
