import Proofs.GSIDontWantRISCV64Ready
noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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


variable {cur cell count : Word} {x : Entry} {m : Machine} {n : Nat}
theorem advance (e : Boundary c p s) (l47 : Live c p s t 47) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some count) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (st : Delta p c.rest (spills c p s) t) :
    ∃ u, Segment c.base c.caller t (advancePath c) u ∧ Live c p s u 11 ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x11 = some c.request ∧ u.regs.get? .x12 = some (count-1) ∧ u.regs.get? .x13 = some (cur+184) ∧ u.regs.get? .x14 = some (cell+c.q.stride) := by
  let m47 := t
  have ptr47 : m47.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have ok47 : c.readable (c.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩
  have read47 : loadWord p m47 (c.request+24) = c.q.stride := by
    exact (requestAt e (ownedChange e st) 24 (by decide)).trans e.fields.2.2.2.2.2.2.1
  let m48 := advanceRegister c.base 47 m47 .x15 (c.q.stride)
  obtain ⟨h47,l48⟩ := l47.load (j:=48) (ptr:=c.request) (a:=c.request+24) (word:=c.q.stride) e
    (.Regidx 11) (.Regidx 15) 24 .x15 id rfl ok47 (alignRead e ok47) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr47))
    read47 put15 rfl (by decide) rfl
  have r47 : Recorded c (event c.base 47 (some (c.request+24,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x11).map (fun y => (y + (24#64),8))) = _
    rw [ptr47]; rfl
  have lhs48 : m48.regs.get? .x14 = some (cell) := by
    simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have rhs48 : m48.regs.get? .x15 = some (c.q.stride) := by
    simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have ex48 := Observed.RISCV64.execute_add (prepared c.base 48 m48) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs48)) (reg15 _ _ ((prepare_read (by decide)).trans rhs48)) (put14 _ _)
  let m49 := advanceRegister c.base 48 m48 .x14 (cell + c.q.stride)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x14 (cell + c.q.stride) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have src49 : m49.regs.get? .x13 = some (cur) := by
    simp (disch := decide) only [m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have ex49 := Observed.RISCV64.execute_addi (prepared c.base 49 m49) _ (.Regidx 13) (.Regidx 13) 184 _
    (reg13 _ _ ((prepare_read (by decide)).trans src49)) (put13 _ _)
  let m50 := advanceRegister c.base 49 m49 .x13 (cur+184)
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x13 (cur+184) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have src50 : m50.regs.get? .x12 = some (count) := by
    simp (disch := decide) only [m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have ex50 := Observed.RISCV64.execute_addi (prepared c.base 50 m50) _ (.Regidx 12) (.Regidx 12) 4095 _
    (reg12 _ _ ((prepare_read (by decide)).trans src50)) (put12 _ _)
  rw [show count + sign_extend (m := 64) (4095 : BitVec 12) = count-1 by rw [BitVec.sub_eq_add_neg]; rfl] at ex50
  let m51 := advanceRegister c.base 50 m50 .x12 (count-1)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x12 (count-1) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  let m52 := redirect c.base 51 11 m51
  obtain ⟨h51,l52⟩ := jump51 e l51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  refine ⟨m52,r47 (r48 (r49 (r50 (r51 (.done _))))),l52,mem,?_,?_,?_,?_,?_,?_⟩
  · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl

end Libp2p.GSIDontWant.RISCV64
