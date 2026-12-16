import Proofs.StreamNewRISCV64Owner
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
def computeIndexPath (c : Call) : List Observation :=
  [event c.base 53 (some (c.frame+40,8)),
   event c.base 54,
   event c.base 55,
   event c.base 56,
   event c.base 57,
   event c.base 58,
   event c.base 59,
   event c.base 60,
   event c.base 61]

theorem computeIndex (e : Boundary c p s) (l53 : Live c p s t 53)
    (nz : slot c.q ≠ 0) (f : Ready c p s t)
    (sp : t.regs.get? .x2 = some (c.frame))
    (state : t.regs.get? .x10 = some (c.state))
    (slotR : t.regs.get? .x13 = some (slot c.q))
    (owner : t.regs.get? .x17 = some (c.state+conn c.q))
    (hd : t.regs.get? .x14 = some (c.q.head)) :
    ∃ u, SegmentAt c t (computeIndexPath c) u ∧ Live c p s u 62 ∧
      u.mem = t.mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x13 = some (index c.q) ∧
      u.regs.get? .x17 = some (c.state+conn c.q) ∧
      u.regs.get? .x14 = some (c.q.head) ∧
      u.regs.get? .x15 = some (word c.q.streams.offset) := by
  let m53 := t
  have ptr53 : m53.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ok53 : c.readable (c.frame+40) 8  := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))⟩
  have read53 : loadWord p m53 (c.frame+40) = word c.q.streams.offset := by
    exact f.start
  let m54 := advanceRegister c.base 53 m53 .x15 (word c.q.streams.offset)
  obtain ⟨h53,l54⟩ := l53.load (j:=54) (ptr:=c.frame) (a:=c.frame+40) (word:=word c.q.streams.offset) e
    (.Regidx 2) (.Regidx 15) 40 .x15 id rfl ok53 (alignRead e ok53) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr53))
    read53 put15 rfl (by decide) rfl
  have r53 : Recorded c (event c.base 53 (some (c.frame+40,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr53]; rfl
  have lhs54 : m54.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have rhs54 : m54.regs.get? .x15 = some (word c.q.streams.offset) := by
    simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ex54 := Observed.RISCV64.execute_sub (prepared c.base 54 m54) _ (.Regidx 15) (.Regidx 13) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs54)) (reg15 _ _ ((prepare_read (by decide)).trans rhs54)) (put13 _ _)
  let m55 := advanceRegister c.base 54 m54 .x13 ((slot c.q) - (word c.q.streams.offset))
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x13 ((slot c.q) - (word c.q.streams.offset)) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have ex55 := ShellSize.RISCV64.execute_lui (prepared c.base 55 m55) (.Regidx 16) 467 _ (put16 _ _)
  let m56 := advanceRegister c.base 55 m55 .x16 (0x1d3000#64)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x16 (0x1d3000#64) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have src56 : m56.regs.get? .x16 = some (0x1d3000#64) := by
    simp (disch := decide) only [m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ex56 := Observed.RISCV64.execute_addi (prepared c.base 56 m56) _ (.Regidx 16) (.Regidx 16) 1959 _
    (reg16 _ _ ((prepare_read (by decide)).trans src56)) (put16 _ _)
  let m57 := advanceRegister c.base 56 m56 .x16 (1914791#64)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x16 (1914791#64) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have src57 : m57.regs.get? .x16 = some (1914791#64) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ex57 := execute_slli12 (prepared c.base 57 m57) _ (.Regidx 16) (.Regidx 16) _
    (reg16 _ _ ((prepare_read (by decide)).trans src57)) (put16 _ _)
  let m58 := advanceRegister c.base 57 m57 .x16 (7842983936#64)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x16 (7842983936#64) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have src58 : m58.regs.get? .x16 = some (7842983936#64) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ex58 := Observed.RISCV64.execute_addi (prepared c.base 58 m58) _ (.Regidx 16) (.Regidx 16) 3918 _
    (reg16 _ _ ((prepare_read (by decide)).trans src58)) (put16 _ _)
  let m59 := advanceRegister c.base 58 m58 .x16 (7842983758#64)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x16 (7842983758#64) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have lhs59 : m59.regs.get? .x13 = some ((slot c.q) - (word c.q.streams.offset)) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have rhs59 : m59.regs.get? .x16 = some (7842983758#64) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ex59 := ShellSize.RISCV64.execute_multiply (prepared c.base 59 m59) (.Regidx 13) (.Regidx 16) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs59)) (reg16 _ _ ((prepare_read (by decide)).trans rhs59)) (put13 _ _)
  let m60 := advanceRegister c.base 59 m59 .x13 (((slot c.q) - (word c.q.streams.offset)) * (7842983758#64))
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x13 (((slot c.q) - (word c.q.streams.offset)) * (7842983758#64)) rfl (by decide) rfl ex59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have src60 : m60.regs.get? .x13 = some (((slot c.q) - (word c.q.streams.offset)) * (7842983758#64)) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ex60 := execute_slli27 (prepared c.base 60 m60) _ (.Regidx 13) (.Regidx 13) _
    (reg13 _ _ ((prepare_read (by decide)).trans src60)) (put13 _ _)
  let m61 := advanceRegister c.base 60 m60 .x13 ((((slot c.q) - (word c.q.streams.offset)) * (7842983758#64)) <<< (27 : Nat))
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x13 ((((slot c.q) - (word c.q.streams.offset)) * (7842983758#64)) <<< (27 : Nat)) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have src61 : m61.regs.get? .x13 = some ((((slot c.q) - (word c.q.streams.offset)) * (7842983758#64)) <<< (27 : Nat)) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]
  have ex61 := execute_srli32 (prepared c.base 61 m61) _ (.Regidx 13) (.Regidx 13) _
    (reg13 _ _ ((prepare_read (by decide)).trans src61)) (put13 _ _)
  let m62 := advanceRegister c.base 61 m61 .x13 (((((slot c.q) - (word c.q.streams.offset)) * (7842983758#64)) <<< (27 : Nat)) >>> (32 : Nat))
  obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x13 (((((slot c.q) - (word c.q.streams.offset)) * (7842983758#64)) <<< (27 : Nat)) >>> (32 : Nat)) rfl (by decide) rfl ex61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  refine ⟨m62,r53 (r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (.done _))))))))),l62,rfl,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [shift_extract,streamIndex e.valid nz,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,sp,state,slotR,owner,hd,BitVec.add_zero]

end Libp2p.StreamNew.RISCV64
