import Proofs.PeerDownRISCV64Publish
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem copyJob (e : Boundary c p s) (l30 : Live c p s t 30)
    (sp : t.regs.get? .x2 = some c.frame)
    (peer : t.regs.get? .x11 = some c.a.peer) (size : t.regs.get? .x7 = some (word c.a.q.id.length))
    (record : t.regs.get? .x12 = some c.a.record) :
    ∃ u, Segment c.base c.caller t (copyJobEvents c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some (copyPC c.base) ∧ u.regs.get? .x1 = some (c.base+164) ∧
      u.regs.get? .x2 = some c.frame ∧ controls u = controls t ∧
      u.regs.get? .x10 = some (c.work) ∧ u.regs.get? .x11 = some (c.a.source) ∧ u.regs.get? .x12 = some (c.a.target) ∧
      u.mem = (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)).mem := by
  let m30 := t
  have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 48
    rfl (put5 _ _)
  let m31 := advanceRegister c.base 30 m30 .x5 (48#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x5 (48#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have p31_2 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ok31 : c.writable (c.frame) := (.inl (.inl rfl))
  let m32 := storeAdvanced p c.base 31 m31 (c.frame) (0)
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (ptr:=c.frame) (a:=c.frame) (word:=0) e
    (.Regidx 0) (.Regidx 2) 0 rfl ok31 (alignWrite e ok31) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p31_2)) rfl rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p31_2]; simp
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have p32_5 : m32.regs.get? .x5 = some (48#64) := by
    simp (disch := decide) only [m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ok32 : c.writable (c.frame+8) := (.inl (.inr (.inl rfl)))
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+8) (48)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=c.frame) (a:=c.frame+8) (word:=48) e
    (.Regidx 5) (.Regidx 2) 8 rfl ok32 (alignWrite e ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) (reg5 _ _ ((prepare_read (by decide)).trans p32_5)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+8,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p32_2]; rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have p33_5 : m33.regs.get? .x5 = some (48#64) := by
    simp (disch := decide) only [m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ok33 : c.writable (c.frame+16) := (.inl (.inr (.inr (.inl rfl))))
  let m34 := storeAdvanced p c.base 33 m33 (c.frame+16) (48)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (ptr:=c.frame) (a:=c.frame+16) (word:=48) e
    (.Regidx 5) (.Regidx 2) 16 rfl ok33 (alignWrite e ok33) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) (reg5 _ _ ((prepare_read (by decide)).trans p33_5)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+16,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p33_2]; rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ok34 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+24) (0)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (ptr:=c.frame) (a:=c.frame+24) (word:=0) e
    (.Regidx 0) (.Regidx 2) 24 rfl ok34 (alignWrite e ok34) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) rfl rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+24,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p34_2]; rfl
  have p35_2 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ok35 : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  let m36 := storeAdvanced p c.base 35 m35 (c.frame+32) (0)
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (ptr:=c.frame) (a:=c.frame+32) (word:=0) e
    (.Regidx 0) (.Regidx 2) 32 rfl ok35 (alignWrite e ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p35_2)) rfl rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+32,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p35_2]; rfl
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have p36_7 : m36.regs.get? .x7 = some (word c.a.q.id.length) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ok36 : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let m37 := storeAdvanced p c.base 36 m36 (c.frame+40) (word c.a.q.id.length)
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (ptr:=c.frame) (a:=c.frame+40) (word:=word c.a.q.id.length) e
    (.Regidx 7) (.Regidx 2) 40 rfl ok36 (alignWrite e ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) (reg7 _ _ ((prepare_read (by decide)).trans p36_7)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+40,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p36_2]; rfl
  have p37_2 : m37.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ex37 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 37 m37) _ (.Regidx 2) (.Regidx 10) .ADDI (c.frame) 0
    (read_x2 _ _ ((prepare_read (by decide)).trans p37_2)) (put10 _ _)
  have same37 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.frame) 0 = c.frame := by
    change c.frame + 0#64 = _
    simp
  rw [same37] at ex37
  let m38 := advanceRegister c.base 37 m37 .x10 (c.frame)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x10 (c.frame) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have p38_11 : m38.regs.get? .x11 = some (c.a.peer) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ex38 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 38 m38) _ (.Regidx 11) (.Regidx 11) .ADDI (c.a.peer) 24
    (reg11 _ _ ((prepare_read (by decide)).trans p38_11)) (put11 _ _)
  let m39 := advanceRegister c.base 38 m38 .x11 (c.a.source)
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x11 (c.a.source) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have p39_12 : m39.regs.get? .x12 = some (c.a.record) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]
  have ex39 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 39 m39) _ (.Regidx 12) (.Regidx 12) .ADDI (c.a.record) 32
    (reg12 _ _ ((prepare_read (by decide)).trans p39_12)) (put12 _ _)
  let m40 := advanceRegister c.base 39 m39 .x12 (c.a.target)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x12 (c.a.target) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  obtain ⟨jump,stable⟩ := transferCopy e l40
  have r40 : Recorded c (event c.base 40) m40 (enterCopy c.base m40) := jump.recorded rfl
  refine ⟨_,(r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (r40 (.done _)))))))))))),stable,read_put _ _ _,?_,?_,?_,?_, ?_, ?_, rfl⟩
  · rw [enterCopy,read_put_other _ _ _ _ (by decide),read_put,linkCopy]
  all_goals simp (disch := decide) only [Call.work,controls,enterCopy_other,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,advance_known,advance_other,store_other,redirected,proceeded,sp,peer,record,size]


end Libp2p.PeerDown.RISCV64
