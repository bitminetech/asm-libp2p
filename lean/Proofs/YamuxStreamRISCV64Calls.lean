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


theorem stepOther (e : Boundary c p s) (l21 : Live c p s t 21)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (out : t.regs.get? .x12 = some (c.actions)) :
    ∃ u, Segment c.base c.caller t (otherPath c) u ∧ Stable p s u ∧
      Args c u (c.base-848) (c.base+100) c.state (c.frame+40) c.actions ∧
      u.mem = (switched c p s).mem := by
  let m21 := t
  have ptr21 : m21.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  let m22 := storeAdvanced p c.base 21 m21 (c.frame+56) (0#64)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (word:=0#64) (ptr:=c.frame) (a:=c.frame+56) e
    (.Regidx 0) (.Regidx 2) 56 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr21))
    rfl rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+56,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map (fun y => (y + (56#64),8))) = _
    rw [ptr21]; rfl
  have eq22 : m22.mem = (switched c p s).mem := storeEq mem _ _ p
  have ptr22 : m22.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have ok22 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (ok16 c)⟩
  have read22 : loadWord p m22 (c.frame+16) = c.state := by
    exact keep16 e ((switchRest e).same eq22)
  let m23 := advanceRegister c.base 22 m22 .x10 (c.state)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok22 (alignRead e ok22) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr22))
    read22 put10 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.frame+16,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr22]; rfl
  have src23 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  have ex23 := Observed.RISCV64.execute_addi (prepared c.base 23 m23) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src23)) (put11 _ _)
  let m24 := advanceRegister c.base 23 m23 .x11 (c.frame+40)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x11 (c.frame+40) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  let m25 := enterOther c.base m24
  obtain ⟨h24,stable⟩ := transferOther e l24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have atCall : Args c m25 (c.base-848) (c.base+100) c.state (c.frame+40) c.actions := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m25; rw [enterOther,read_put_other _ _ _ _ (by decide),read_put,linkOther]
    all_goals simp (disch := decide) only [m25,m24,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,BitVec.add_zero]
  refine ⟨m25,r21 (r22 (r23 (r24 (.done _)))),stable,atCall,?_⟩
  exact eq22

theorem stepMake (e : Boundary c p s) (l36 : Live c p s t 36)
    (mem : t.mem = (found c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (out : t.regs.get? .x12 = some (c.actions))
    (bl : t.regs.get? .x14 = some (c.q.backlog)) :
    ∃ u, Segment c.base c.caller t (makePath c) u ∧ Stable p s u ∧
      Args c u (c.base-1888) (c.base+176) c.state (c.frame+40) c.actions ∧
      u.mem = (creating c p s).mem := by
  let m36 := t
  have src36 : m36.regs.get? .x14 = some (c.q.backlog) := by
    simp (disch := decide) only [m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  have ex36 := Observed.RISCV64.execute_addi (prepared c.base 36 m36) _ (.Regidx 14) (.Regidx 14) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src36)) (put14 _ _)
  let m37 := advanceRegister c.base 36 m36 .x14 (c.q.backlog+1)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x14 (c.q.backlog+1) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ptr37 : m37.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  have val37 : m37.regs.get? .x14 = some (c.q.backlog+1) := by
    simp (disch := decide) only [m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  let m38 := storeAdvanced p c.base 37 m37 (c.frame+72) (c.q.backlog+1)
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=c.q.backlog+1) (ptr:=c.frame) (a:=c.frame+72) e
    (.Regidx 14) (.Regidx 2) 72 rfl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg14 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+72,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr37]; rfl
  have eq38 : m38.mem = (incremented c p s).mem := storeEq mem _ _ p
  have ptr38 : m38.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  have ok38 : c.readable (c.frame+16) 8  := ⟨rfl,.inl (ok16 c)⟩
  have read38 : loadWord p m38 (c.frame+16) = c.state := by
    exact keep16 e ((incRest e).same eq38)
  let m39 := advanceRegister c.base 38 m38 .x10 (c.state)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=c.frame) (a:=c.frame+16) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok38 (alignRead e ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr38))
    read38 put10 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+16,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr38]; rfl
  have ptr39 : m39.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  have ok39 : c.readable (c.frame+24) 8  := ⟨rfl,.inl (ok24 c)⟩
  have read39 : loadWord p m39 (c.frame+24) = c.request := by
    exact keep24 e ((incRest e).same (u:=m39) eq38)
  let m40 := advanceRegister c.base 39 m39 .x11 (c.request)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=c.frame) (a:=c.frame+24) (word:=c.request) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok39 (alignRead e ok39) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr39))
    read39 put11 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.frame+24,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr39]; rfl
  have ptr40 : m40.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  have ok40 : c.readable (c.request) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read40 : loadWord p m40 (c.request) = conn c.q := by
    have own := ownedChange e ((incRest e).same (u:=m40) eq38)
    have g := requestAt e own 0 (by decide)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at g
    exact g.trans e.inputs.connection
  let m41 := advanceRegister c.base 40 m40 .x14 (conn c.q)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=c.request) (a:=c.request) (word:=conn c.q) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok40 (alignRead e ok40) (BitVec.add_zero _)
    (reg11 _ _ ((prepare_read (by decide)).trans ptr40))
    read40 put14 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.request,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x11).map (fun y => (y + (0#64),8))) = _
    rw [ptr40]; simp
  have ptr41 : m41.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  have val41 : m41.regs.get? .x14 = some (conn c.q) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  let m42 := storeAdvanced p c.base 41 m41 (c.frame+40) (conn c.q)
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (word:=conn c.q) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 14) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr41))
    (reg14 _ _ ((prepare_read (by decide)).trans val41)) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+40,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr41]; rfl
  have src42 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  have ex42 := Observed.RISCV64.execute_addi (prepared c.base 42 m42) _ (.Regidx 2) (.Regidx 11) 40 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src42)) (put11 _ _)
  let m43 := advanceRegister c.base 42 m42 .x11 (c.frame+40)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x11 (c.frame+40) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  let m44 := enterMake c.base m43
  obtain ⟨h43,stable⟩ := transferMake e l43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have atCall : Args c m44 (c.base-1888) (c.base+176) c.state (c.frame+40) c.actions := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · unfold m44; rw [enterMake,read_put_other _ _ _ _ (by decide),read_put,linkMake]
    all_goals simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,out,bl,BitVec.add_zero]
  refine ⟨m44,r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (.done _)))))))),stable,atCall,?_⟩
  exact storeEq eq38 _ _ p

theorem stepReset (e : Boundary c p s) {w : Machine} (l55 : Live c p s t 55)
    (mem : t.mem = w.mem) (sp : t.regs.get? .x2 = some c.frame)
    (co : loadWord p w (c.frame+64) = c.state+conn c.q) :
    ∃ u, Segment c.base c.caller t (resetPath c) u ∧ Stable p s u ∧
      (u.regs.get? .PC = some (c.base-768) ∧ u.regs.get? .x1 = some (c.base+236) ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some (c.state+conn c.q+1632) ∧
      u.regs.get? .x11 = some (c.frame+48)) ∧ u.mem = w.mem := by
  let m55 := t
  have ptr55 : m55.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ok55 : c.readable (c.frame+64) 8  := ⟨rfl,.inl (ok64 c)⟩
  have read55 : loadWord p m55 (c.frame+64) = c.state+conn c.q := by
    exact (congrFun (sameRead p mem) _).trans co
  let m56 := advanceRegister c.base 55 m55 .x10 (c.state+conn c.q)
  obtain ⟨h55,l56⟩ := l55.load (j:=56) (ptr:=c.frame) (a:=c.frame+64) (word:=c.state+conn c.q) e
    (.Regidx 2) (.Regidx 10) 64 .x10 id rfl ok55 (alignRead e ok55) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr55))
    read55 put10 rfl (by decide) rfl
  have r55 : Recorded c (event c.base 55 (some (c.frame+64,8))) m55 m56 := by
    apply h55.recorded
    change event c.base 55 ((m55.regs.get? .x2).map (fun y => (y + (64#64),8))) = _
    rw [ptr55]; rfl
  have src56 : m56.regs.get? .x10 = some (c.state+conn c.q) := by
    simp (disch := decide) only [m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ex56 := Observed.RISCV64.execute_addi (prepared c.base 56 m56) _ (.Regidx 10) (.Regidx 10) 1632 _
    (reg10 _ _ ((prepare_read (by decide)).trans src56)) (put10 _ _)
  let m57 := advanceRegister c.base 56 m56 .x10 (c.state+conn c.q+1632)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x10 (c.state+conn c.q+1632) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have src57 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  have ex57 := Observed.RISCV64.execute_addi (prepared c.base 57 m57) _ (.Regidx 2) (.Regidx 11) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src57)) (put11 _ _)
  let m58 := advanceRegister c.base 57 m57 .x11 (c.frame+48)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x11 (c.frame+48) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  let m59 := enterReset c.base m58
  obtain ⟨h58,stable⟩ := transferReset e l58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have atCall : m59.regs.get? .PC = some (c.base-768) ∧ m59.regs.get? .x1 = some (c.base+236) ∧
      m59.regs.get? .x2 = some c.frame ∧ m59.regs.get? .x10 = some (c.state+conn c.q+1632) ∧
      m59.regs.get? .x11 = some (c.frame+48) := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m59; rw [enterReset,read_put_other _ _ _ _ (by decide),read_put,linkReset]
    all_goals simp (disch := decide) only [m59,m58,m57,m56,m55,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFirst_other,enterOther_other,enterMake_other,enterReset_other,sp,BitVec.add_zero]
  refine ⟨m59,r55 (r56 (r57 (r58 (.done _)))),stable,atCall,?_⟩
  exact mem

end Libp2p.YamuxStream.RISCV64
