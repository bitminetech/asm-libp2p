import Proofs.YamuxStreamRISCV64Lookup
noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


theorem stepParity (e : Boundary c p s) (l27 : Live c p s t 27)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (out : t.regs.get? .x12 = some (c.actions)) :
    ∃ u, Segment c.base c.caller t (parityPath c) u ∧ Live c p s u (if (c.q.flags ^^^ c.q.stream.wire) &&& 1#64 = 0#64 then 60 else 33) ∧ u.mem = (found c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x12 = some (c.actions) ∧ u.regs.get? .x13 = some (c.state+conn c.q) := by
  let m27 := t
  have ptr27 : m27.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have ok27 : c.readable (c.frame+64) 8  := ⟨rfl,.inl (ok64 c)⟩
  have read27 : loadWord p m27 (c.frame+64) = c.state+conn c.q := by
    exact (congrFun (sameRead p mem) _).trans (connFound e)
  let m28 := advanceRegister c.base 27 m27 .x13 (c.state+conn c.q)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+64) (word:=c.state+conn c.q) e
    (.Regidx 2) (.Regidx 13) 64 .x13 id rfl ok27 (alignRead e ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr27))
    read27 put13 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+64,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr27]; rfl
  have ptr28 : m28.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have ok28 : c.readable (c.state+conn c.q+8) 8 := ⟨rfl,.inl (connW e 8 (by decide) (by decide))⟩
  have read28 : loadWord p m28 (c.state+conn c.q+8) = c.q.flags := by
    exact (congrFun (sameRead p (t:=m28) mem) _).trans ((stateFound e 8 (by decide)).trans e.inputs.flags)
  let m29 := advanceRegister c.base 28 m28 .x14 (c.q.flags)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+8) (word:=c.q.flags) e
    (.Regidx 13) (.Regidx 14) 8 .x14 id rfl ok28 (alignRead e ok28) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr28))
    read28 put14 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.state+conn c.q+8,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x13).map (fun y => (y + (8#64),8))) = _
    rw [ptr28]; rfl
  have ptr29 : m29.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have ok29 : c.readable (c.frame+48) 8  := ⟨rfl,.inl (ok48 c)⟩
  have read29 : loadWord p m29 (c.frame+48) = c.q.stream.wire := by
    exact (congrFun (sameRead p (t:=m29) mem) _).trans (wireFound e)
  let m30 := advanceRegister c.base 29 m29 .x15 (c.q.stream.wire)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+48) (word:=c.q.stream.wire) e
    (.Regidx 2) (.Regidx 15) 48 .x15 id rfl ok29 (alignRead e ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29))
    read29 put15 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+48,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr29]; rfl
  have lhs30 : m30.regs.get? .x14 = some (c.q.flags) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have rhs30 : m30.regs.get? .x15 = some (c.q.stream.wire) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have ex30 := execute_xor (prepared c.base 30 m30) _ (.Regidx 15) (.Regidx 14) (.Regidx 14) _ _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs30)) (reg15 _ _ ((prepare_read (by decide)).trans rhs30)) (put14 _ _)
  let m31 := advanceRegister c.base 30 m30 .x14 (c.q.flags ^^^ c.q.stream.wire)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x14 (c.q.flags ^^^ c.q.stream.wire) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have src31 : m31.regs.get? .x14 = some ((c.q.flags ^^^ c.q.stream.wire)) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have ex31 := ShellSize.RISCV64.execute_andi (prepared c.base 31 m31) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src31)) (put14 _ _)
  let m32 := advanceRegister c.base 31 m31 .x14 ((c.q.flags ^^^ c.q.stream.wire) &&& 1#64)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x14 ((c.q.flags ^^^ c.q.stream.wire) &&& 1#64) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have branchVal32 : m32.regs.get? .x14 = some ((c.q.flags ^^^ c.q.stream.wire) &&& 1#64) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  let m33 := go c.base 32 60 m32 ((c.q.flags ^^^ c.q.stream.wire) &&& 1#64 = 0#64)
  obtain ⟨h32,l33⟩ := l32.choose (j:=60) (k:=33) e rfl ((c.q.flags ^^^ c.q.stream.wire) &&& 1#64 = 0#64)
    (branch32 e l32 branchVal32)
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  refine ⟨m33,r27 (r28 (r29 (r30 (r31 (r32 (.done _)))))),l33,(go_mem _ _ _ _ _).trans mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]

theorem stepBacklog (e : Boundary c p s) (l33 : Live c p s t 33)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (out : t.regs.get? .x12 = some (c.actions))
    (co : t.regs.get? .x13 = some (c.state+conn c.q)) :
    ∃ u, Segment c.base c.caller t (backlogPath c) u ∧ Live c p s u (if 256 ≤ c.q.backlog.toNat then 55 else 36) ∧ u.mem = (found c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x12 = some (c.actions) ∧ u.regs.get? .x14 = some (c.q.backlog) := by
  let m33 := t
  have ptr33 : m33.regs.get? .x13 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,co,BitVec.add_zero]
  have ok33 : c.readable (c.state+conn c.q+1536) 8 := ⟨rfl,.inl (connW e 1536 (by decide) (by decide))⟩
  have read33 : loadWord p m33 (c.state+conn c.q+1536) = c.q.backlog := by
    exact (congrFun (sameRead p mem) _).trans ((stateFound e 1536 (by decide)).trans e.inputs.backlog)
  let m34 := advanceRegister c.base 33 m33 .x14 (c.q.backlog)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.state+conn c.q) (a:=c.state+conn c.q+1536) (word:=c.q.backlog) e
    (.Regidx 13) (.Regidx 14) 1536 .x14 id rfl ok33 (alignRead e ok33) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr33))
    read33 put14 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.state+conn c.q+1536,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x13).map (fun y => (y + (1536#64),8))) = _
    rw [ptr33]; rfl
  have ex34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _ (.Regidx 0) (.Regidx 15) 256 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 34 m34) = .ok 0#64 _ from rfl) (put15 _ _)
  let m35 := advanceRegister c.base 34 m34 .x15 (256#64)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x15 (256#64) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have branchVal35 : m35.regs.get? .x14 = some (c.q.backlog) := by
    simp (disch := decide) only [m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,co,BitVec.add_zero]
  have sumVal : m35.regs.get? .x15 = some 256#64 := by
    simp (disch := decide) only [m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,co,BitVec.add_zero]
  let m36 := go c.base 35 55 m35 (256 ≤ c.q.backlog.toNat)
  obtain ⟨h35,l36⟩ := l35.choose (j:=55) (k:=36) e rfl (256 ≤ c.q.backlog.toNat)
    (branch35 e l35 branchVal35 sumVal)
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  refine ⟨m36,r33 (r34 (r35 (.done _))),l36,(go_mem _ _ _ _ _).trans mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m36,m35,m34,m33,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,co,BitVec.add_zero]

end Libp2p.YamuxStream.RISCV64
