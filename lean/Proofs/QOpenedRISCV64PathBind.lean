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


theorem stepBind (e : Boundary c p s)  (l73 : Live c p s t 73) (mem : t.mem = (pending c p h).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (bindPath c) u ∧ Stable p s u ∧ bindArgs c p h u := by
  let m73 := t
  have ptr73 : m73.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m73,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ok73 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read73 : loadWord p m73 (c.frame+16) = c.state := by
    exact keep16 e (t:=m73) (st.same rfl)
  let m74 := advanceRegister c.base 73 m73 .x10 (c.state)
  obtain ⟨h73,l74⟩ := l73.load (j:=74) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok73 (alignRead e ok73) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr73))
    read73 put10 rfl (by decide) rfl
  have r73 : Recorded c (event c.base 73 (some (c.frame+16,8))) m73 m74 := by
    apply h73.recorded
    change event c.base 73 ((m73.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr73]; rfl
  have src74 : m74.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m74,m73,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ex74 := Observed.RISCV64.execute_addi (prepared c.base 74 m74) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src74)) (put11 _ _)
  let m75 := advanceRegister c.base 74 m74 .x11 (c.frame+40)
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x11 (c.frame+40) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  let m76 := enterBind c.base m75
  obtain ⟨h75,stable⟩ := transferBind e l75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  refine ⟨m76,r73 (r74 (r75 (.done _))),stable,⟨?_,?_,?_,?_,?_⟩,mem⟩
  · exact read_put _ _ _
  · unfold m76 enterBind
    rw [read_put_other _ _ _ _ (by decide),read_put,linkBind]
  · simp (disch := decide) only [m76,m75,m74,m73,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m76,m75,m74,m73,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m76,m75,m74,m73,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
