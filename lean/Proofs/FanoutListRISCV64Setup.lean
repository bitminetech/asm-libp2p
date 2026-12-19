import Proofs.FanoutListRISCV64Choose
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure DrawAt (c : Call) (p : Mapping) (s t : Machine) : Prop extends Held c p s t where
  pc : t.regs.get? .PC = some c.shuffle
  stack : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some (c.base+104)
  list : t.regs.get? .x10 = some c.a.list
  range : t.regs.get? .x11 = some c.rangePtr
  drbg : t.regs.get? .x12 = some c.a.drbg
  first : (view p t).read64 c.rangePtr = 0
  size : (view p t).read64 (c.rangePtr+8) = word (pool c.a.q).length

theorem setup (e : Boundary c p s) (h : At c p s t (c.base+72)) (d : Collected c.a (view p t)) :
    ∃ u, Segment c.base c.caller t (setupEvents c) u ∧ DrawAt c p s u ∧ Collected c.a (view p u) := by
  have saved0 := h.saved
  have d0 := d
  have f0 := h.frame
  have w1 : c.localWord (c.frame+64) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let n1 := (view p t).write64 (c.frame+64) (0)
  have saved1 : Slots c s n1 := by
    unfold n1
    exact saved0.temp e w1 (temp64 c) _
  have d1 : Collected c.a n1 :=
    (localUntouched e (view p t) w1 _).collected e.geometry d0
  have w2 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let n2 := n1.write64 (c.frame+72) (word (pool c.a.q).length)
  have saved2 : Slots c s n2 := by
    unfold n2
    exact saved1.temp e w2 (temp72 c) _
  have d2 : Collected c.a n2 :=
    (localUntouched e n1 w2 _).collected e.geometry d1
  have lo : n2.read64 (c.frame+64) = 0 := by
    simp only [n1,n2]
    rw [(keepStore _ _ (e.isolated _ w2 _ w1 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have hi : n2.read64 (c.frame+72) = word (pool c.a.q).length := by
    simp only [n1,n2]
    exact RandomBlock.store_load _ _ _
  let m18 := t
  have l18 : Live c p s m18 18 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok18 : c.access (c.frame+16) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
  have value18 : loadWord p m18 (c.frame+16) = c.a.transfer := by
    rw [readView]; exact h.saved.transfer
  let m19 := advanceRegister c.base 18 m18 .x11 (c.a.transfer)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.transfer) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok18 (e.readAligned _ _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) value18 put11 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+16,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p18_2]; rfl
  have p19_2 : m19.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok19 : c.access (c.frame+24) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩)
  have value19 : loadWord p m19 (c.frame+24) = c.a.list := by
    rw [readView]; exact h.saved.list
  let m20 := advanceRegister c.base 19 m19 .x10 (c.a.list)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.list) e
    (.Regidx 2) (.Regidx 10) 24 .x10 id rfl ok19 (e.readAligned _ _ ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p19_2)) value19 put10 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+24,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p19_2]; rfl
  have p20_11 : m20.regs.get? .x11 = some (c.a.transfer) := by
    simp (disch := decide) only [m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok20 : c.access (c.a.transfer) 8 := (.inl ⟨rfl,.inr (.inl (.inl rfl))⟩)
  have value20 : loadWord p m20 (c.a.transfer) = word (pool c.a.q).length := by
    rw [readView]; exact d.count
  let m21 := advanceRegister c.base 20 m20 .x5 (word (pool c.a.q).length)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.a.transfer) (a:=c.a.transfer) (word:=word (pool c.a.q).length) e
    (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ok20 (e.readAligned _ _ ok20) (by change c.a.transfer + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p20_11)) value20 put5 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.a.transfer,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p20_11]; simp
  have p21_2 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok21 : c.writable (c.frame+64) := (.inl w1)
  let m22 := storeAdvanced p c.base 21 m21 (c.frame+64) (0)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (ptr:=c.frame) (a:=c.frame+64) (word:=0) e
    (.Regidx 0) (.Regidx 2) 64 rfl ok21 (e.writeAligned _ ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p21_2)) rfl rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+64,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p21_2]; rfl
  have p22_2 : m22.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p22_5 : m22.regs.get? .x5 = some (word (pool c.a.q).length) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok22 : c.writable (c.frame+72) := (.inl w2)
  let m23 := storeAdvanced p c.base 22 m22 (c.frame+72) (word (pool c.a.q).length)
  obtain ⟨h22,l23⟩ := l22.store (j:=23) (ptr:=c.frame) (a:=c.frame+72) (word:=word (pool c.a.q).length) e
    (.Regidx 5) (.Regidx 2) 72 rfl ok22 (e.writeAligned _ ok22) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p22_2)) (reg5 _ _ ((prepare_read (by decide)).trans p22_5)) rfl
  have r22 : Recorded c (event c.base 22 (some (c.frame+72,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p22_2]; rfl
  have p23_2 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex23 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 23 m23) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p23_2)) (put11 _ _)
  let m24 := advanceRegister c.base 23 m23 .x11 (c.rangePtr)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x11 (c.rangePtr) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have p24_2 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok24 : c.access (c.frame+40) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value24 : loadWord p m24 (c.frame+40) = c.a.drbg := by
    rw [readView]
    have mem : view p m24 = n2 := by
      change view p m23 = n2
      unfold m23 m22
      rw [store_view e,store_view e]; rfl
    rw [mem]; exact saved2.drbg
  let m25 := advanceRegister c.base 24 m24 .x12 (c.a.drbg)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.drbg) e
    (.Regidx 2) (.Regidx 12) 40 .x12 id rfl ok24 (e.readAligned _ _ ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p24_2)) value24 put12 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+40,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p24_2]; rfl
  obtain ⟨call,stable⟩ := transferPermute e l25
  let u := enterPermute c.base m25
  have mem : view p u = n2 := by
    change view p m23 = n2
    unfold m23 m22
    rw [store_view e,store_view e]; rfl
  have frame : Same c p s u := (f0.store e ok21 0).store e ok22 (word (pool c.a.q).length)
  refine ⟨u,(r18 (r19 (r20 (r21 (r22 (r23 (r24 (call.recorded (data:=none) rfl (.done _))))))))),
    ⟨⟨stable,frame,by rw [mem]; exact saved2⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩,by rw [mem]; exact d2⟩
  · exact read_put _ _ _
  · simp (disch := decide) only [u,enterPermute_other,m25,m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · unfold u enterPermute
    rw [read_put_other _ _ _ _ (by decide),read_put,linkPermute]
  · simp (disch := decide) only [u,enterPermute_other,m25,m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · simp (disch := decide) only [u,enterPermute_other,m25,m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · simp (disch := decide) only [u,enterPermute_other,m25,m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · rw [mem]; exact lo
  · rw [mem]; simpa [Call.rangePtr,BitVec.add_assoc] using hi

end Libp2p.FanoutList.RISCV64
