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


theorem stepRequest (e : Boundary c p s)  (l68 : Live c p s t 68) (mem : t.mem = m.mem) (st : Delta p c.rest (spills c p s) t)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (requestPath c) u ∧ Stable p s u ∧ notifyArgs c p m u := by
  let m68 := t
  have ex68 := Observed.RISCV64.execute_addi (prepared c.base 68 m68) _ (.Regidx 0) (.Regidx 13) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 68 m68) = .ok 0#64 _ from rfl) (put13 _ _)
  let m69 := advanceRegister c.base 68 m68 .x13 (32#64)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x13 (32#64) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have ptr69 : m69.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val69 : m69.regs.get? .x13 = some (32#64) := by
    simp (disch := decide) only [m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m70 := storeAdvanced p c.base 69 m69 (c.frame+72) (32#64)
  have ok69 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))
  obtain ⟨h69,l70⟩ := l69.store (j:=70) (word:=32#64) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 13) (.Regidx 2) 72 rfl ok69 (alignWrite e ok69) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr69))
    (reg13 _ _ ((prepare_read (by decide)).trans val69)) rfl
  have r69 : Recorded c (event c.base 69 (some (c.frame+72,8))) m69 m70 := by
    apply h69.recorded
    change event c.base 69 ((m69.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr69]; rfl
  have st70 : Delta p c.rest (spills c p s) m70 := packet e (t:=m69) (st.same rfl) 72 (by decide) (by decide) (by decide) (32#64)
  have ex70 := Observed.RISCV64.execute_addi (prepared c.base 70 m70) _ (.Regidx 0) (.Regidx 13) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 70 m70) = .ok 0#64 _ from rfl) (put13 _ _)
  let m71 := advanceRegister c.base 70 m70 .x13 (12#64)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x13 (12#64) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have ptr71 : m71.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have val71 : m71.regs.get? .x13 = some (12#64) := by
    simp (disch := decide) only [m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  let m72 := storeAdvanced p c.base 71 m71 (c.frame+80) (12#64)
  have ok71 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,rfl⟩ : c.writable (c.frame+80))
  obtain ⟨h71,l72⟩ := l71.store (j:=72) (word:=12#64) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 13) (.Regidx 2) 80 rfl ok71 (alignWrite e ok71) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr71))
    (reg13 _ _ ((prepare_read (by decide)).trans val71)) rfl
  have r71 : Recorded c (event c.base 71 (some (c.frame+80,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr71]; rfl
  have st72 : Delta p c.rest (spills c p s) m72 := packet e (t:=m71) (st70.same rfl) 80 (by decide) (by decide) (by decide) (12#64)
  have ptr72 : m72.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ok72 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32))⟩
  have read72 : loadWord p m72 (c.frame+32) = c.actions := by
    exact keep32 e (t:=m72) (st72.same rfl)
  let m73 := advanceRegister c.base 72 m72 .x10 (c.actions)
  obtain ⟨h72,l73⟩ := l72.load (j:=73) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok72 (alignRead e ok72) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr72))
    read72 put10 rfl (by decide) rfl
  have r72 : Recorded c (event c.base 72 (some (c.frame+32,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr72]; rfl
  have src73 : m73.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m73,m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  have ex73 := Observed.RISCV64.execute_addi (prepared c.base 73 m73) _ (.Regidx 2) (.Regidx 11) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src73)) (put11 _ _)
  let m74 := advanceRegister c.base 73 m73 .x11 (c.frame+72)
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x11 (c.frame+72) rfl (by decide) rfl ex73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  let m75 := enterNotify c.base m74
  obtain ⟨h74,stable⟩ := transferNotify e l74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  refine ⟨m75,r68 (r69 (r70 (r71 (r72 (r73 (r74 (.done _))))))),stable,⟨?_,?_,?_,?_,?_⟩,(storeEq (storeEq mem (c.frame+72) (32#64) p) (c.frame+80) (12#64) p)⟩
  · exact read_put _ _ _
  · unfold m75 enterNotify
    rw [read_put_other _ _ _ _ (by decide),read_put,linkNotify]
  · simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m75,m74,m73,m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
