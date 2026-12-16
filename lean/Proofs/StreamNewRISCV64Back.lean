import Proofs.StreamNewRISCV64Connect
noncomputable section
namespace Libp2p.StreamNew.RISCV64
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
theorem previousAddr (c : Call) :
    c.state + previous c.q + 120 = c.state + word ((previous c.q).toNat+120) := by
  simp [word,BitVec.ofNat_add,BitVec.add_assoc]

theorem previousW (e : Boundary c p s) (prev : c.q.head ≠ -1) :
    c.writable (c.state+previous c.q+120) := by
  rw [previousAddr]
  have rng := previousRange e.valid prev
  apply stateW e _ _ (by omega)
  have align := e.valid.table
  have eq : previous c.q = word (c.q.streams.offset+c.q.head.toNat * 368) := by
    simp [previous,word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [eq,word,BitVec.toNat_ofNat]
  have := align.2.1
  omega

theorem back (e : Boundary c p s) (l68 : Live c p s t 68)
    (prev : c.q.head ≠ -1) (d : Delta p c.rest (spills c p s) t)
    (sp : t.regs.get? .x2 = some (c.frame))
    (state : t.regs.get? .x10 = some (c.state))
    (idxR : t.regs.get? .x13 = some (index c.q))
    (hd : t.regs.get? .x14 = some (c.q.head))
    (baseR : t.regs.get? .x15 = some (word c.q.streams.offset)) :
    ∃ u, SegmentAt c t (backPath c) u ∧ Live c p s u 73 ∧
      u.mem = (storeWord p t (c.state+previous c.q+120) (index c.q)).mem ∧ Delta p c.rest (spills c p s) u ∧
      u.regs.get? .x2 = some (c.frame) := by
  let m68 := t
  have ex68 := Observed.RISCV64.execute_addi (prepared c.base 68 m68) _ (.Regidx 0) (.Regidx 16) 368 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 68 m68) = .ok 0#64 _ from rfl) (put16 _ _)
  let m69 := advanceRegister c.base 68 m68 .x16 (368#64)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x16 (368#64) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have lhs69 : m69.regs.get? .x14 = some (c.q.head) := by
    simp (disch := decide) only [m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  have rhs69 : m69.regs.get? .x16 = some (368#64) := by
    simp (disch := decide) only [m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  have ex69 := ShellSize.RISCV64.execute_multiply (prepared c.base 69 m69) (.Regidx 14) (.Regidx 16) (.Regidx 14) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs69)) (reg16 _ _ ((prepare_read (by decide)).trans rhs69)) (put14 _ _)
  let m70 := advanceRegister c.base 69 m69 .x14 ((c.q.head) * (368#64))
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x14 ((c.q.head) * (368#64)) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have lhs70 : m70.regs.get? .x15 = some (word c.q.streams.offset) := by
    simp (disch := decide) only [m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  have rhs70 : m70.regs.get? .x14 = some (c.q.head * 368#64) := by
    simp (disch := decide) only [m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  have ex70 := Observed.RISCV64.execute_add (prepared c.base 70 m70) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) _ _
    (reg15 _ _ ((prepare_read (by decide)).trans lhs70)) (reg14 _ _ ((prepare_read (by decide)).trans rhs70)) (put14 _ _)
  let m71 := advanceRegister c.base 70 m70 .x14 (previous c.q)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x14 (previous c.q) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have lhs71 : m71.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  have rhs71 : m71.regs.get? .x14 = some (previous c.q) := by
    simp (disch := decide) only [m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  have ex71 := Observed.RISCV64.execute_add (prepared c.base 71 m71) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs71)) (reg14 _ _ ((prepare_read (by decide)).trans rhs71)) (put14 _ _)
  let m72 := advanceRegister c.base 71 m71 .x14 (c.state + previous c.q)
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x14 (c.state + previous c.q) rfl (by decide) rfl ex71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have ptr72 : m72.regs.get? .x14 = some (c.state+previous c.q) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  have val72 : m72.regs.get? .x13 = some (index c.q) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]
  let m73 := storeAdvanced p c.base 72 m72 (c.state+previous c.q+120) (index c.q)
  obtain ⟨h72,l73⟩ := l72.store (j:=73) (word:=index c.q) (ptr:=c.state+previous c.q) (a:=c.state+previous c.q+120) e
    (.Regidx 13) (.Regidx 14) 120 rfl (previousW e prev) (alignWrite e (previousW e prev)) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans ptr72))
    (reg13 _ _ ((prepare_read (by decide)).trans val72)) rfl
  have r72 : Recorded c (event c.base 72 (some (c.state+previous c.q+120,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x14).map (fun y => (y + (120#64),8))) = _
    rw [ptr72]; rfl
  have st : Delta p c.rest (spills c p s) (storeWord p t (c.state+previous c.q+120) (index c.q)) := by
    refine Delta.set e d (previousW e prev) ?_ _
    intro x h
    rw [previousAddr] at h
    exact .inr (.inl (statePart e (by have := previousRange e.valid prev; omega) h))
  refine ⟨m73,r68 (r69 (r70 (r71 (r72 (.done _))))),l73,rfl,st.same rfl,?_⟩
  all_goals simp (disch := decide) only [m73,m72,m71,m70,m69,m68,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,idxR,hd,baseR,BitVec.add_zero]

end Libp2p.StreamNew.RISCV64
