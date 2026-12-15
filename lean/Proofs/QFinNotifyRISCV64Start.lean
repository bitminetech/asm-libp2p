import Proofs.ObservedRISCV64
import Proofs.QFinNotifyRISCV64Ready
noncomputable section
namespace Libp2p.QFinNotify.RISCV64
open Libp2p.StreamRemoteFin hiding word
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem dup (e : Boundary c p s) (hc : closed c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.state+24,8)),event c.base 1,event c.base 2] u ∧
      Ready c p s u 32 (c.q.flags) s := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have fields := e.inputs
  obtain ⟨flags,kind,size,off,cnt,hd⟩ := fields
  let t1 := advanceRegister c.base 0 t0 .x13 (c.q.flags)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.state) (a:=c.state+24) (word:=c.q.flags) e
    (.Regidx 10) (.Regidx 13) 24 .x13 id rfl ⟨rfl,.inl rfl⟩ (aligned_offset _ 24 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans e.statePtr)) flags put13 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.state+24,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x10).map (fun x => (x + 24#64,8))) = _
    rw [e.statePtr]; rfl
  let m1 := prepared c.base 1 t1
  have lhs1 := reg13 m1 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex1 := ShellSize.RISCV64.execute_andi m1 _ (.Regidx 13) (.Regidx 14) 64 _ lhs1 (put14 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x14 (c.q.flags &&& 64#64)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x14 (c.q.flags &&& 64#64) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex2
  erw [if_neg hc] at ex2
  let t3 := redirect c.base 2 32 t2
  obtain ⟨h2,l3⟩ := l2.taken (j:=32) e ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePtr
  have r11at3 : t3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.actionPtr
  have r13at3 : t3.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t3,?_,l3,r10at3,r11at3,by intro bad;exact False.elim ((by decide : ¬(32 : Fin 36).val < 25) bad),r13at3,rfl⟩
  exact edge0 (edge1 (edge2 (.done _)))

theorem fresh (e : Boundary c p s) (hc : ¬closed c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.state+24,8)),event c.base 1,event c.base 2] u ∧
      Ready c p s u 3 (c.q.flags) s := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  have fields := e.inputs
  obtain ⟨flags,kind,size,off,cnt,hd⟩ := fields
  let t1 := advanceRegister c.base 0 t0 .x13 (c.q.flags)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.state) (a:=c.state+24) (word:=c.q.flags) e
    (.Regidx 10) (.Regidx 13) 24 .x13 id rfl ⟨rfl,.inl rfl⟩ (aligned_offset _ 24 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans e.statePtr)) flags put13 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.state+24,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x10).map (fun x => (x + 24#64,8))) = _
    rw [e.statePtr]; rfl
  let m1 := prepared c.base 1 t1
  have lhs1 := reg13 m1 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex1 := ShellSize.RISCV64.execute_andi m1 _ (.Regidx 13) (.Regidx 14) 64 _ lhs1 (put14 m1 _)
  let t2 := advanceRegister c.base 1 t1 .x14 (c.q.flags &&& 64#64)
  obtain ⟨h1,l2⟩ := l1.writeReg (j:=2) e .x14 (c.q.flags &&& 64#64) rfl (by decide) rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex2
  erw [if_pos (Classical.not_not.mp hc)] at ex2
  let t3 := proceed c.base 2 t2
  obtain ⟨h2,l3⟩ := l2.fall (j:=3) e rfl ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  have r10at3 : t3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.statePtr
  have r11at3 : t3.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.actionPtr
  have r5at3 : t3.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t3,t2,t1,advance_other,proceeded,redirected,store_other]
    exact e.inputPtr
  have r13at3 : t3.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [t3,t2,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t3,?_,l3,r10at3,r11at3,fun _ => r5at3,r13at3,rfl⟩
  exact edge0 (edge1 (edge2 (.done _)))

theorem pending (e : Boundary c p s) (d : Ready c p s t 3 (c.q.flags) s) (hs : ¬sent c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 3,event c.base 4,event c.base 5] u ∧
      Ready c p s u 7 (marked c.q) s := by
  let t3 := t
  have l3 := d.live
  let m3 := prepared c.base 3 t3
  have lhs3 := reg13 m3 _ ((prepare_read (by decide)).trans d.flags)
  have ex3 := BehaviourPenalty.RISCV64.execute_ori m3 _ (.Regidx 13) (.Regidx 13) 64 _ lhs3 (put13 m3 _)
  let t4 := advanceRegister c.base 3 t3 .x13 (remote c.q)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x13 (remote c.q) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  let m4 := prepared c.base 4 t4
  have lhs4 := reg13 m4 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex4 := ShellSize.RISCV64.execute_andi m4 _ (.Regidx 13) (.Regidx 14) 16 _ lhs4 (put14 m4 _)
  let t5 := advanceRegister c.base 4 t4 .x14 (remote c.q &&& 16#64)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x14 (remote c.q &&& 16#64) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have ex5 := branch5 e l5 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex5
  erw [if_pos ((sentTest _).mpr hs)] at ex5
  let t6 := redirect c.base 5 7 t5
  obtain ⟨h5,l6⟩ := l5.taken (j:=7) e ex5
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  have r10at6 : t6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at6 : t6.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at6 : t6.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at6 : t6.regs.get? .x13 = some (remote c.q) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t6,?_,l6,r10at6,r11at6,fun _ => r5at6,by rw [marked,if_neg hs]; exact r13at6,d.mem⟩
  exact edge3 (edge4 (edge5 (.done _)))

theorem sentPath (e : Boundary c p s) (d : Ready c p s t 3 (c.q.flags) s) (hs : sent c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 3,event c.base 4,event c.base 5] u ∧
      Ready c p s u 6 (remote c.q) s := by
  let t3 := t
  have l3 := d.live
  let m3 := prepared c.base 3 t3
  have lhs3 := reg13 m3 _ ((prepare_read (by decide)).trans d.flags)
  have ex3 := BehaviourPenalty.RISCV64.execute_ori m3 _ (.Regidx 13) (.Regidx 13) 64 _ lhs3 (put13 m3 _)
  let t4 := advanceRegister c.base 3 t3 .x13 (remote c.q)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x13 (remote c.q) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  let m4 := prepared c.base 4 t4
  have lhs4 := reg13 m4 _ ((prepare_read (by decide)).trans (advance_known _ _ _ _ _ (by decide)))
  have ex4 := ShellSize.RISCV64.execute_andi m4 _ (.Regidx 13) (.Regidx 14) 16 _ lhs4 (put14 m4 _)
  let t5 := advanceRegister c.base 4 t4 .x14 (remote c.q &&& 16#64)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x14 (remote c.q &&& 16#64) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have ex5 := branch5 e l5 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex5
  erw [if_neg (mt (sentTest _).mp (Classical.not_not.mpr hs))] at ex5
  let t6 := proceed c.base 5 t5
  obtain ⟨h5,l6⟩ := l5.fall (j:=6) e rfl ex5
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  have r10at6 : t6.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at6 : t6.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at6 : t6.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t6,t5,t4,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  have r13at6 : t6.regs.get? .x13 = some (remote c.q) := by
    simp (disch := decide) only [t6,t5,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  refine ⟨t6,?_,l6,r10at6,r11at6,fun _ => r5at6,r13at6,d.mem⟩
  exact edge3 (edge4 (edge5 (.done _)))

theorem dead (e : Boundary c p s) (d : Ready c p s t 6 (remote c.q) s) (hs : sent c.q) :
    ∃ u, Segment c.base c.caller t [event c.base 6] u ∧
      Ready c p s u 7 (marked c.q) s := by
  let t6 := t
  have l6 := d.live
  let m6 := prepared c.base 6 t6
  have lhs6 := reg13 m6 _ ((prepare_read (by decide)).trans d.flags)
  have ex6 := BehaviourPenalty.RISCV64.execute_ori m6 _ (.Regidx 13) (.Regidx 13) 256 _ lhs6 (put13 m6 _)
  let t7 := advanceRegister c.base 6 t6 .x13 (remote c.q ||| 256#64)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x13 (remote c.q ||| 256#64) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  have r10at7 : t7.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t7,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at7 : t7.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t7,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r5at7 : t7.regs.get? .x5 = some (c.input) := by
    simp (disch := decide) only [t7,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  refine ⟨t7,?_,l7,r10at7,r11at7,fun _ => r5at7,by rw [marked,if_pos hs]; exact (advance_known _ _ _ _ _ (by decide)),d.mem⟩
  exact edge6 (.done _)

end Libp2p.QFinNotify.RISCV64
