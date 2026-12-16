import Proofs.ConnNewRISCV64Lookup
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



theorem issue (e : Boundary c p s) (l22 : Live c p s t 22)
    (mem : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) :
    ∃ u, SegmentAt c t (heapPath c) u ∧ Stable p s u ∧
      Args c u (c.base-224) (c.base+112) c.state (c.frame+64) (c.frame+72) ∧
      u.mem = (storeWord p (checked c p s) (c.frame+64) 65552).mem := by
  let m22 := t
  have ex22 := ShellSize.RISCV64.execute_lui (prepared c.base 22 m22) (.Regidx 14) 16 _ (put14 _ _)
  let m23 := advanceRegister c.base 22 m22 .x14 65536
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x14 65536 rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have src23 : m23.regs.get? .x14 = some (65536#64) := by
    simp (disch := decide) only [m23,m22,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state] <;> rfl
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _ (.Regidx 14) (.Regidx 14) 16 _
    (reg14 _ _ ((prepare_read (by decide)).trans src23)) (put14 _ _)
  let m24 := advanceRegister c.base 23 m23 .x14 (65536#64+16)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x14 (65536#64+16) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state] <;> rfl
  have val24 : m24.regs.get? .x14 = some (65552#64) := by
    simp (disch := decide) only [m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state] <;> rfl
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+64) (65552#64)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=65552#64) (ptr:=c.frame) (a:=c.frame+64) e
    (.Regidx 14) (.Regidx 2) 64 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr24))
    (reg14 _ _ ((prepare_read (by decide)).trans val24)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+64,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr24]; rfl
  have src25 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state] <;> rfl
  have ex25 := Observed.RISCV64.execute_addi (prepared c.base 25 m25) _ (.Regidx 2) (.Regidx 11) 64 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src25)) (put11 _ _)
  let m26 := advanceRegister c.base 25 m25 .x11 (c.frame+64)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x11 (c.frame+64) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have src26 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state] <;> rfl
  have ex26 := Observed.RISCV64.execute_addi (prepared c.base 26 m26) _ (.Regidx 2) (.Regidx 12) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src26)) (put12 _ _)
  let m27 := advanceRegister c.base 26 m26 .x12 (c.frame+72)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x12 (c.frame+72) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  let m28 := enterHeap c.base m27
  obtain ⟨h27,stable⟩ := transferHeap e l27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have atCall : Args c m28 (c.base-224) (c.base+112) c.state (c.frame+64) (c.frame+72) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m28; rw [enterHeap,read_put_other _ _ _ _ (by decide),read_put,linkHeap]
    all_goals simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,sp,state] <;> rfl
  exact ⟨m28,r22 (r23 (r24 (r25 (r26 (r27 (.done _)))))),stable,atCall,storeEq mem (c.frame+64) 65552 p⟩

end Libp2p.ConnNew.RISCV64
