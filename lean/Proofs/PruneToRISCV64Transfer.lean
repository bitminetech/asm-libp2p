import Proofs.PruneToRISCV64Compute
noncomputable section
namespace Libp2p.PruneTo.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def convertPC (b : Address) := b-64
def enterConvert (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 36 s) .nextPC (convertPC base)) .x1
    (sequentialTarget base 36)) .PC (convertPC base)

theorem transferConvert (e : Boundary c p s) (l : Live c p s t 36) :
    Edge c 36 t (enterConvert c.base t) ∧ Stable p s (enterConvert c.base t) := by
  have prep : Stable p s (prepared c.base 36 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 36 t).regs.get? .PC = some (sitePC c.base 36) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 36 + (-208#21).signExtend 64 = convertPC c.base := by
    change c.base + 144#64 + (-208#21).signExtend 64 = c.base - 64
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 36 + (-208#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.convertEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 36 t) (sitePC c.base 36) (sequentialTarget c.base 36)
    (-208#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkConvert (b : Address) : sequentialTarget b 36 = b+148 := by
  change b + 144#64 + 4#64 = b + 148#64
  rw [BitVec.add_assoc]; rfl

theorem enterConvert_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterConvert b s).regs.get? r = s.regs.get? r := by
  rw [enterConvert,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




def prunePC (b : Address) := b-4976
def enterPrune (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 39 s) .nextPC (prunePC base)) .x1
    (sequentialTarget base 39)) .PC (prunePC base)

theorem transferPrune (e : Boundary c p s) (l : Live c p s t 39) :
    Edge c 39 t (enterPrune c.base t) ∧ Stable p s (enterPrune c.base t) := by
  have prep : Stable p s (prepared c.base 39 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 39 t).regs.get? .PC = some (sitePC c.base 39) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 39 + (-5132#21).signExtend 64 = prunePC c.base := by
    change c.base + 156#64 + (-5132#21).signExtend 64 = c.base - 4976
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 39 + (-5132#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.targetEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 39 t) (sitePC c.base 39) (sequentialTarget c.base 39)
    (-5132#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkPrune (b : Address) : sequentialTarget b 39 = b+160 := by
  change b + 156#64 + 4#64 = b + 160#64
  rw [BitVec.add_assoc]; rfl

theorem enterPrune_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterPrune b s).regs.get? r = s.regs.get? r := by
  rw [enterPrune,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




theorem transfer (e : Boundary c p s) (h : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (update c) u ∧ Stable p s u ∧
      u.mem = (joined c p s).mem ∧ u.regs.get? .x2 = some c.frame ∧
      BackoffSecs.RISCV64.Entry p u (c.base-64) (c.frame+24) (c.frame+96) (c.base+148) := by
  let m30 := t
  have l30 := h.live
  have ptr30 : m30.regs.get? .x15 = some (cell c.state c.q) := by
    simp (disch := decide) only [m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have val30 : m30.regs.get? .x12 = some (deadline c.q) := by
    simp (disch := decide) only [m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have ok30 : c.writable (cell c.state c.q+16) := .inr (.inr (.inl rfl))
  let m31 := storeAdvanced p c.base 30 m30 (cell c.state c.q+16) (deadline c.q)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (word:=deadline c.q) (ptr:=cell c.state c.q) (a:=cell c.state c.q+16) e
    (.Regidx 12) (.Regidx 15) 16 rfl ok30 (e.aligned _ (.inr ⟨rfl,ok30⟩)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans ptr30))
    (reg12 _ _ ((prepare_read (by decide)).trans val30)) rfl
  have r30 : Recorded c (event c.base 30 (some (cell c.state c.q+16,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x15).map (fun y => (y + (16#64),8))) = _
    rw [ptr30]; rfl
  have ptr31 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have val31 : m31.regs.get? .x16 = some (peerOffset c.q) := by
    simp (disch := decide) only [m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have ok31 : c.writable (c.frame+72) := .inr (.inr (.inr (.inl rfl)))
  let m32 := storeAdvanced p c.base 31 m31 (c.frame+72) (peerOffset c.q)
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (word:=peerOffset c.q) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok31 (e.aligned _ (.inr ⟨rfl,ok31⟩)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr31))
    (reg16 _ _ ((prepare_read (by decide)).trans val31)) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+72,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr31]; rfl
  have ptr32 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have val32 : m32.regs.get? .x17 = some (topicOffset c.q) := by
    simp (disch := decide) only [m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have ok32 : c.writable (c.frame+80) := .inr (.inr (.inr (.inr (.inl rfl))))
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+80) (topicOffset c.q)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (word:=topicOffset c.q) (ptr:=c.frame) (a:=c.frame+80) e
    (.Regidx 17) (.Regidx 2) 80 rfl ok32 (e.aligned _ (.inr ⟨rfl,ok32⟩)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr32))
    (reg17 _ _ ((prepare_read (by decide)).trans val32)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+80,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map (fun y => (y + (80#64),8))) = _
    rw [ptr32]; rfl
  have ptr33 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have val33 : m33.regs.get? .x5 = some (c.q.duration) := by
    simp (disch := decide) only [m33,m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have ok33 : c.writable (c.frame+24) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  let m34 := storeAdvanced p c.base 33 m33 (c.frame+24) (c.q.duration)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (word:=c.q.duration) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 5) (.Regidx 2) 24 rfl ok33 (e.aligned _ (.inr ⟨rfl,ok33⟩)) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr33))
    (reg5 _ _ ((prepare_read (by decide)).trans val33)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+24,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr33]; rfl
  have sp34 : m34.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have ex34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _ (.Regidx 2) (.Regidx 10) 24 _
    (read_x2 _ _ ((prepare_read (by decide)).trans sp34)) (put10 _ _)
  let m35 := advanceRegister c.base 34 m34 .x10 (c.frame+24)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x10 (c.frame+24) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have sp35 : m35.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  have ex35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _ (.Regidx 2) (.Regidx 11) 96 _
    (read_x2 _ _ ((prepare_read (by decide)).trans sp35)) (put11 _ _)
  let m36 := advanceRegister c.base 35 m35 .x11 (c.frame+96)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x11 (c.frame+96) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  obtain ⟨edge,stable⟩ := transferConvert e l36
  have r36 : Recorded c (event c.base 36) m36 (enterConvert c.base m36) := edge.recorded rfl
  have mem : (enterConvert c.base m36).mem = (joined c p s).mem :=
    storeEq (storeEq (storeEq (storeEq (h.mem) (cell c.state c.q+16) (deadline c.q) p) (c.frame+72) (peerOffset c.q) p) (c.frame+80) (topicOffset c.q) p) (c.frame+24) (c.q.duration) p
  have sp : (enterConvert c.base m36).regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]
  refine ⟨_,r30 (r31 (r32 (r33 (r34 (r35 (r36 (.done _))))))),stable,mem,sp,e.converter _ stable (read_put _ _ _) ?_ sp ?_ ?_ mem⟩
  · rw [enterConvert,read_put_other _ _ _ _ (by decide),read_put,linkConvert]
  all_goals simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,advance_other,advance_known,store_other,enterConvert_other,h.x2,h.x12,h.x15,h.x16,h.x17,h.x5]

end Libp2p.PruneTo.RISCV64
