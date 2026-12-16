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


theorem stepBranch (e : Boundary c p s) (l16 : Live c p s t 16)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ u, Segment c.base c.caller t (branchPath c) u ∧ Live c p s u (if c.q.side = 0#64 then 26 else 20) ∧ u.mem = (found c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x12 = some (c.actions) ∧ u.regs.get? .x13 = some (lookup c.q c.q.side) := by
  let m16 := t
  have d := foundRest e
  have value := foundValue e
  have ptr16 : m16.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ok16 : c.readable (c.frame+32) 8  := ⟨rfl,.inl (ok32 c)⟩
  have read16 : loadWord p m16 (c.frame+32) = c.actions := by
    exact keep32 e (d.same mem)
  let m17 := advanceRegister c.base 16 m16 .x12 (c.actions)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok16 (alignRead e ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr16))
    read16 put12 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+32,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr16]; rfl
  have ptr17 : m17.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ok17 : c.readable (c.actions) 8 := ⟨rfl,.inl (outputW c)⟩
  have read17 : loadWord p m17 (c.actions) = lookup c.q c.q.side := by
    exact (congrFun (sameRead p (t:=m17) mem) _).trans value
  let m18 := advanceRegister c.base 17 m17 .x13 (lookup c.q c.q.side)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.actions) (a:=c.actions) (word:=lookup c.q c.q.side) e
    (.Regidx 12) (.Regidx 13) 0 .x13 id rfl ok17 (alignRead e ok17) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr17))
    read17 put13 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.actions,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr17]; simp
  have ptr18 : m18.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ok18 : c.readable (c.frame+56) 8  := ⟨rfl,.inl (ok56 c)⟩
  have read18 : loadWord p m18 (c.frame+56) = c.q.side := by
    exact (congrFun (sameRead p (t:=m18) mem) _).trans (sideFound e)
  let m19 := advanceRegister c.base 18 m18 .x14 (c.q.side)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+56) (word:=c.q.side) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok18 (alignRead e ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr18))
    read18 put14 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+56,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr18]; rfl
  have branchVal19 : m19.regs.get? .x14 = some (c.q.side) := by
    simp (disch := decide) only [m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  let m20 := go c.base 19 26 m19 (c.q.side = 0#64)
  obtain ⟨h19,l20⟩ := l19.choose (j:=26) (k:=20) e rfl (c.q.side = 0#64)
    (branch19 e l19 branchVal19)
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  refine ⟨m20,r16 (r17 (r18 (r19 (.done _)))),l20,(go_mem _ _ _ _ _).trans mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,m17,m16,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]

theorem stepTestNew (e : Boundary c p s) {w : Machine} (l44 : Live c p s t 44)
    (mem : t.mem = w.mem) (sp : t.regs.get? .x2 = some c.frame)
    (d : Delta p c.rest (spills c p s) w) (value : loadWord p w c.actions = StreamNew.slot c.q.stream) :
    ∃ u, Segment c.base c.caller t (testNewPath c) u ∧ Live c p s u (if StreamNew.slot c.q.stream = 0#64 then 55 else 47) ∧ u.mem = w.mem ∧
      u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x13 = some (StreamNew.slot c.q.stream) := by
  let m44 := t
  have ptr44 : m44.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m44,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ok44 : c.readable (c.frame+32) 8  := ⟨rfl,.inl (ok32 c)⟩
  have read44 : loadWord p m44 (c.frame+32) = c.actions := by
    exact keep32 e (d.same mem)
  let m45 := advanceRegister c.base 44 m44 .x12 (c.actions)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=c.frame) (a:=c.frame+32) (word:=c.actions) e
    (.Regidx 2) (.Regidx 12) 32 .x12 id rfl ok44 (alignRead e ok44) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr44))
    read44 put12 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (c.frame+32,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr44]; rfl
  have ptr45 : m45.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m45,m44,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ok45 : c.readable (c.actions) 8 := ⟨rfl,.inl (outputW c)⟩
  have read45 : loadWord p m45 (c.actions) = StreamNew.slot c.q.stream := by
    exact (congrFun (sameRead p (t:=m45) mem) _).trans value
  let m46 := advanceRegister c.base 45 m45 .x13 (StreamNew.slot c.q.stream)
  obtain ⟨h45,l46⟩ := l45.load (j:=46) (ptr:=c.actions) (a:=c.actions) (word:=StreamNew.slot c.q.stream) e
    (.Regidx 12) (.Regidx 13) 0 .x13 id rfl ok45 (alignRead e ok45) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans ptr45))
    read45 put13 rfl (by decide) rfl
  have r45 : Recorded c (event c.base 45 (some (c.actions,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x12).map (fun y => (y + (0#64),8))) = _
    rw [ptr45]; simp
  have branchVal46 : m46.regs.get? .x13 = some (StreamNew.slot c.q.stream) := by
    simp (disch := decide) only [m46,m45,m44,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  let m47 := go c.base 46 55 m46 (StreamNew.slot c.q.stream = 0#64)
  obtain ⟨h46,l47⟩ := l46.choose (j:=55) (k:=47) e rfl (StreamNew.slot c.q.stream = 0#64)
    (branch46 e l46 branchVal46)
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  refine ⟨m47,r44 (r45 (r46 (.done _))),l47,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  all_goals simp (disch := decide) only [m47,m46,m45,m44,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]

theorem stepCheck (e : Boundary c p s) (l20 : Live c p s t 20)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (out : t.regs.get? .x12 = some (c.actions))
    (hit : t.regs.get? .x13 = some (lookup c.q c.q.side)) :
    ∃ u, Segment c.base c.caller t (checkPath c) u ∧ Live c p s u (if lookup c.q c.q.side ≠ 0#64 then 62 else 21) ∧ u.mem = (found c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x12 = some (c.actions) := by
  let m20 := t
  have branchVal20 : m20.regs.get? .x13 = some (lookup c.q c.q.side) := by
    simp (disch := decide) only [m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,hit,BitVec.add_zero]
  let m21 := go c.base 20 62 m20 (lookup c.q c.q.side ≠ 0#64)
  obtain ⟨h20,l21⟩ := l20.choose (j:=62) (k:=21) e rfl (lookup c.q c.q.side ≠ 0#64)
    (branch20 e l20 branchVal20)
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  refine ⟨m21,r20 (.done _),l21,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  all_goals simp (disch := decide) only [m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,hit,BitVec.add_zero]

theorem stepDuplicate (e : Boundary c p s) (l26 : Live c p s t 26)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (out : t.regs.get? .x12 = some (c.actions))
    (hit : t.regs.get? .x13 = some (lookup c.q c.q.side)) :
    ∃ u, Segment c.base c.caller t (duplicatePath c) u ∧ Live c p s u (if lookup c.q c.q.side ≠ 0#64 then 60 else 27) ∧ u.mem = (found c p s).mem ∧
      u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x12 = some (c.actions) := by
  let m26 := t
  have branchVal26 : m26.regs.get? .x13 = some (lookup c.q c.q.side) := by
    simp (disch := decide) only [m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,hit,BitVec.add_zero]
  let m27 := go c.base 26 60 m26 (lookup c.q c.q.side ≠ 0#64)
  obtain ⟨h26,l27⟩ := l26.choose (j:=60) (k:=27) e rfl (lookup c.q c.q.side ≠ 0#64)
    (branch26 e l26 branchVal26)
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  refine ⟨m27,r26 (.done _),l27,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  all_goals simp (disch := decide) only [m27,m26,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,hit,BitVec.add_zero]

end Libp2p.YamuxStream.RISCV64
