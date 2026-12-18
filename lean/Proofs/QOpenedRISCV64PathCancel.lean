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


theorem stepCancel (e : Boundary c p s)  (l37 : Live c p s t 37) (mem : t.mem = h.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state)) :
    ∃ u, Segment c.base c.caller t (cancelPath c) u ∧ Stable p s u ∧ cancelArgs c p h u := by
  let m37 := t
  have ex37 := Observed.RISCV64.execute_addi (prepared c.base 37 m37) _ (.Regidx 0) (.Regidx 13) 4 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 37 m37) = .ok 0#64 _ from rfl) (put13 _ _)
  let m38 := advanceRegister c.base 37 m37 .x13 (4#64)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x13 (4#64) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have ptr38 : m38.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  have val38 : m38.regs.get? .x13 = some (4#64) := by
    simp (disch := decide) only [m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  let m39 := storeAdvanced p c.base 38 m38 (c.frame+64) (4#64)
  have ok38 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,rfl⟩ : c.writable (c.frame+64))
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=4#64) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 13) (.Regidx 2) 64 rfl ok38 (alignWrite e ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg13 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+64,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr38]; rfl
  have st39 : Delta p c.rest (spills c p s) m39 := packet e (t:=m38) (st.same rfl) 64 (by decide) (by decide) (by decide) (4#64)
  have src39 : m39.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  have ex39 := Observed.RISCV64.execute_addi (prepared c.base 39 m39) _ (.Regidx 2) (.Regidx 11) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src39)) (put11 _ _)
  let m40 := advanceRegister c.base 39 m39 .x11 (c.frame+48)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x11 (c.frame+48) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ptr40 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  have ok40 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  have read40 : loadWord p m40 (c.frame+32) = c.actions := by
    exact keep32 e (t:=m40) (st39.same rfl)
  let m41 := advanceRegister c.base 40 m40 .x12 (c.actions)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok40 (alignRead e ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put12 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+32,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr40]; rfl
  let m42 := enterCancel c.base m41
  obtain ⟨h41,stable⟩ := transferCancel e l41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  refine ⟨m42,r37 (r38 (r39 (r40 (r41 (.done _))))),stable,⟨?_,?_,?_,?_,?_⟩,?_,(storeEq mem (c.frame+64) (4#64) p)⟩
  · exact read_put _ _ _
  · unfold m42 enterCancel
    rw [read_put_other _ _ _ _ (by decide),read_put,linkCancel]
  · simp (disch := decide) only [m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m42,m41,m40,m39,m38,m37,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
