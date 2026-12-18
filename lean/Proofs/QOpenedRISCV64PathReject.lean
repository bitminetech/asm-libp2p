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


theorem stepReject (e : Boundary c p s) (val : loadWord p (pending c p h) (c.state+1504) = word c.q.events) (l67 : Live c p s t 67) (mem : t.mem = (pending c p h).mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (rejectPath c) u ∧ Stable p s u ∧ rejectArgs c p h u := by
  let m67 := t
  have ptr67 : m67.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ok67 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16))⟩
  have read67 : loadWord p m67 (c.frame+16) = c.state := by
    exact keep16 e (t:=m67) (st.same rfl)
  let m68 := advanceRegister c.base 67 m67 .x10 (c.state)
  obtain ⟨h67,l68⟩ := l67.load (j:=68) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok67 (alignRead e ok67) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr67))
    read67 put10 rfl (by decide) rfl
  have r67 : Recorded c (event c.base 67 (some (c.frame+16,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr67]; rfl
  have ptr68 : m68.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ok68 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (baseWrite e 1504 (by decide) (by decide))⟩
  have read68 : loadWord p m68 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m68.mem = (pending c p h).mem from mem)]
    exact val
  let m69 := advanceRegister c.base 68 m68 .x14 (word c.q.events)
  obtain ⟨h68,l69⟩ := l68.load (j:=69) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 10) (.Regidx 14) 1504 .x14 id rfl ok68 (alignRead e ok68) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr68))
    read68 put14 rfl (by decide) rfl
  have r68 : Recorded c (event c.base 68 (some (c.state+1504,8))) m68 m69 := by
    apply h68.recorded
    change event c.base 68 ((m68.regs.get? .x10).map (fun y => (y + (1504#64),8))) = _
    rw [ptr68]; rfl
  have lhs69 : m69.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have rhs69 : m69.regs.get? .x14 = some (word c.q.events) := by
    simp (disch := decide) only [m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ex69 := Observed.RISCV64.execute_add (prepared c.base 69 m69) _ (.Regidx 14) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs69)) (reg14 _ _ ((prepare_read (by decide)).trans rhs69)) (put10 _ _)
  let m70 := advanceRegister c.base 69 m69 .x10 (c.state + word c.q.events)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x10 (c.state + word c.q.events) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have src70 : m70.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  have ex70 := Observed.RISCV64.execute_addi (prepared c.base 70 m70) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src70)) (put11 _ _)
  let m71 := advanceRegister c.base 70 m70 .x11 (c.frame+40)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x11 (c.frame+40) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  let m72 := enterReject c.base m71
  obtain ⟨h71,stable⟩ := transferReject e l71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  refine ⟨m72,r67 (r68 (r69 (r70 (r71 (.done _))))),stable,⟨?_,?_,?_,?_,?_⟩,mem⟩
  · exact read_put _ _ _
  · unfold m72 enterReject
    rw [read_put_other _ _ _ _ (by decide),read_put,linkReject]
  · simp (disch := decide) only [m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m72,m71,m70,m69,m68,m67,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
