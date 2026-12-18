import Proofs.GSIDontWantRISCV64Spill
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
theorem transmit (e : Boundary c p s) (l36 : Live c p s t 36) (mem : t.mem = m.mem) (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) (num : t.regs.get? .x12 = some (word n)) (ix : t.regs.get? .x13 = some cur) (loc : t.regs.get? .x14 = some cell) (st : Delta p c.rest (spills c p s) t) (h : RowAt c p s cur cell x n m)
    (yes : eligible c.q cur x) :
    ∃ u v, Segment c.base c.caller t (sendPath c) u ∧ Piece c p u v (.transmit x) ∧
      Live c p s v 42 ∧ v.regs.get? .x2 = some c.frame ∧
      Delta p c.rest (spills c p s) v ∧ Delta p c.edits (spilled c p cur n cell m) v ∧
      v.mem = (submit c p cur n cell x m).mem := by
  let m36 := t
  have ptr36 : m36.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have val36 : m36.regs.get? .x12 = some (word n) := by
    simp (disch := decide) only [m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  let m37 := storeAdvanced p c.base 36 m36 (c.frame+32) (word n)
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (word:=word n) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 12) (.Regidx 2) 32 rfl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32)) (alignWrite e (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg12 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+32,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr36]; rfl
  have ptr37 : m37.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have val37 : m37.regs.get? .x13 = some (cur) := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  let m38 := storeAdvanced p c.base 37 m37 (c.frame+40) (cur)
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=cur) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 13) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg13 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+40,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr37]; rfl
  have ptr38 : m38.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have val38 : m38.regs.get? .x14 = some (cell) := by
    simp (disch := decide) only [m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  let m39 := storeAdvanced p c.base 38 m38 (c.frame+48) (cell)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=cell) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr38))
    (reg14 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+48,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun y => (y + (48#64),8))) = _
    rw [ptr38]; rfl
  have src39 : m39.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have ex39 := Observed.RISCV64.execute_addi (prepared c.base 39 m39) _ (.Regidx 11) (.Regidx 11) 48 _
    (reg11 _ _ ((prepare_read (by decide)).trans src39)) (put11 _ _)
  let m40 := advanceRegister c.base 39 m39 .x11 (c.request+48)
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x11 (c.request+48) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have ptr40 : m40.regs.get? .x11 = some (c.request+48) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have val40 : m40.regs.get? .x13 = some cur := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  let m41 := storeAdvanced p c.base 40 m40 (c.request+48+40) cur
  have ok : c.writable (c.request+48+40) := .inr rfl
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (word:=cur)
    (ptr:=c.request+48) (a:=c.request+48+40) e
    (.Regidx 13) (.Regidx 11) 40 rfl ok (alignWrite e ok) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr40))
    (reg13 _ _ ((prepare_read (by decide)).trans val40)) rfl
  have r40 : Recorded c (event c.base 40 (some (c.request+48+40,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map (fun y => (y + (40#64),8))) = _
    rw [ptr40]; rfl
  let m42 := enterSend c.base m41
  obtain ⟨h41,stable⟩ := transferSend e l41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have args : Args c m42 (c.base-52528) (c.base+168) (c.request+48) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m42; rw [enterSend,read_put_other _ _ _ _ (by decide),read_put,linkSend]
    all_goals simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterSend_other,sp,state,input,num,ix,loc,BitVec.add_zero] <;> rfl
  have mm : m42.mem = (passed c p cur n cell m).mem :=
    storeEq (storeEq (storeEq (storeEq mem (c.frame+32) (word n) p) (c.frame+40) cur p)
      (c.frame+48) cell p) (c.request+48+40) cur p
  have entry := h.invoke yes m42 stable args mm
  obtain ⟨v,run,keep,pc,stack,_,_,res,foot⟩ := GSSendIds.RISCV64.verified entry
  have stable' : Stable p m42 v :=
    ⟨keep.registers,keep.tags,keep.effects,keep.cycles,keep.choices,keep.ordinary⟩
  have ch : Delta p (sendCall c x).full m42 v := foot
  have fx := ((passedEdits e cur n cell m).same mm).chain ch (h.sendSpace yes)
  have mods := (spillRest e (st.same mem.symm) cur n cell).chain fx (fun _ g => .inr g)
  exact ⟨m42,v,r36 (r37 (r38 (r39 (r40 (r41 (.done _)))))),⟨entry,run⟩,
    ⟨stable.trans stable',keepImage e (ownedChange e mods) (fun _ a => a),pc⟩,
    stack,mods,fx,res.trans (childEq p (sendCall c x) mm)⟩

end Libp2p.GSIDontWant.RISCV64
