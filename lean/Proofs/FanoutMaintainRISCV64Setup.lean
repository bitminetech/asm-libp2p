import Proofs.FanoutMaintainRISCV64Scan
import Proofs.FanoutMaintainRISCV64Jump
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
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
  link : t.regs.get? .x1 = some (c.base+300)
  list : t.regs.get? .x10 = some c.a.list
  range : t.regs.get? .x11 = some c.rangePtr
  drbg : t.regs.get? .x12 = some c.a.drbg
  first : (view p t).read64 c.rangePtr = 0
  size : (view p t).read64 (c.rangePtr+8) = word (pool c.a.q).length

theorem setup (e : Boundary c p s) (h : At c p s t (c.base+268)) (d : Collected c.a (view p t)) :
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
  let m67 := t
  have l67 : Live c p s m67 67 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p67_2 : m67.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok67 : c.access (c.frame+16) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
  have value67 : loadWord p m67 (c.frame+16) = c.a.transfer := by
    rw [readView]; exact h.saved.transfer
  let m68 := advanceRegister c.base 67 m67 .x11 (c.a.transfer)
  obtain ⟨h67,l68⟩ := l67.load (j:=68) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.transfer) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok67 (e.readAligned _ _ ok67) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p67_2)) value67 put11 rfl (by decide) rfl
  have r67 : Recorded c (event c.base 67 (some (c.frame+16,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p67_2]; rfl
  have p68_2 : m68.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok68 : c.access (c.frame+24) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩)
  have value68 : loadWord p m68 (c.frame+24) = c.a.list := by
    rw [readView]; exact h.saved.list
  let m69 := advanceRegister c.base 68 m68 .x10 (c.a.list)
  obtain ⟨h68,l69⟩ := l68.load (j:=69) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.list) e
    (.Regidx 2) (.Regidx 10) 24 .x10 id rfl ok68 (e.readAligned _ _ ok68) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p68_2)) value68 put10 rfl (by decide) rfl
  have r68 : Recorded c (event c.base 68 (some (c.frame+24,8))) m68 m69 := by
    apply h68.recorded
    change event c.base 68 ((m68.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p68_2]; rfl
  have p69_11 : m69.regs.get? .x11 = some (c.a.transfer) := by
    simp (disch := decide) only [m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok69 : c.access (c.a.transfer) 8 := (.inl ⟨rfl,.inr (.inl (.inl rfl))⟩)
  have value69 : loadWord p m69 (c.a.transfer) = word (pool c.a.q).length := by
    rw [readView]; exact d.count
  let m70 := advanceRegister c.base 69 m69 .x5 (word (pool c.a.q).length)
  obtain ⟨h69,l70⟩ := l69.load (j:=70) (ptr:=c.a.transfer) (a:=c.a.transfer) (word:=word (pool c.a.q).length) e
    (.Regidx 11) (.Regidx 5) 0 .x5 id rfl ok69 (e.readAligned _ _ ok69) (by change c.a.transfer + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p69_11)) value69 put5 rfl (by decide) rfl
  have r69 : Recorded c (event c.base 69 (some (c.a.transfer,8))) m69 m70 := by
    apply h69.recorded
    change event c.base 69 ((m69.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p69_11]; simp
  have p70_2 : m70.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok70 : c.writable (c.frame+64) := (.inl w1)
  let m71 := storeAdvanced p c.base 70 m70 (c.frame+64) (0)
  obtain ⟨h70,l71⟩ := l70.store (j:=71) (ptr:=c.frame) (a:=c.frame+64) (word:=0) e
    (.Regidx 0) (.Regidx 2) 64 rfl ok70 (e.writeAligned _ ok70) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p70_2)) rfl rfl
  have r70 : Recorded c (event c.base 70 (some (c.frame+64,8))) m70 m71 := by
    apply h70.recorded
    change event c.base 70 ((m70.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p70_2]; rfl
  have p71_2 : m71.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p71_5 : m71.regs.get? .x5 = some (word (pool c.a.q).length) := by
    simp (disch := decide) only [m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok71 : c.writable (c.frame+72) := (.inl w2)
  let m72 := storeAdvanced p c.base 71 m71 (c.frame+72) (word (pool c.a.q).length)
  obtain ⟨h71,l72⟩ := l71.store (j:=72) (ptr:=c.frame) (a:=c.frame+72) (word:=word (pool c.a.q).length) e
    (.Regidx 5) (.Regidx 2) 72 rfl ok71 (e.writeAligned _ ok71) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p71_2)) (reg5 _ _ ((prepare_read (by decide)).trans p71_5)) rfl
  have r71 : Recorded c (event c.base 71 (some (c.frame+72,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p71_2]; rfl
  have p72_2 : m72.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m72,m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex72 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 72 m72) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p72_2)) (put11 _ _)
  let m73 := advanceRegister c.base 72 m72 .x11 (c.rangePtr)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x11 (c.rangePtr) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have p73_2 : m73.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m73,m72,m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok73 : c.access (c.frame+40) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value73 : loadWord p m73 (c.frame+40) = c.a.drbg := by
    rw [readView]
    have mem : view p m73 = n2 := by
      change view p m72 = n2
      unfold m72 m71
      rw [store_view e,store_view e]; rfl
    rw [mem]; exact saved2.drbg
  let m74 := advanceRegister c.base 73 m73 .x12 (c.a.drbg)
  obtain ⟨h73,l74⟩ := l73.load (j:=74) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.drbg) e
    (.Regidx 2) (.Regidx 12) 40 .x12 id rfl ok73 (e.readAligned _ _ ok73) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p73_2)) value73 put12 rfl (by decide) rfl
  have r73 : Recorded c (event c.base 73 (some (c.frame+40,8))) m73 m74 := by
    apply h73.recorded
    change event c.base 73 ((m73.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p73_2]; rfl
  obtain ⟨call,stable⟩ := transferPermute e l74
  let u := enterPermute c.base m74
  have mem : view p u = n2 := by
    change view p m72 = n2
    unfold m72 m71
    rw [store_view e,store_view e]; rfl
  have frame : Same c p s u := (f0.store e ok70 0).store e ok71 (word (pool c.a.q).length)
  refine ⟨u,(r67 (r68 (r69 (r70 (r71 (r72 (r73 (call.recorded (data:=none) rfl (.done _))))))))),
    ⟨⟨stable,frame,by rw [mem]; exact saved2⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩,by rw [mem]; exact d2⟩
  · exact read_put _ _ _
  · simp (disch := decide) only [u,enterPermute_other,m74,m73,m72,m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · unfold u enterPermute
    rw [read_put_other _ _ _ _ (by decide),read_put,linkPermute]
  · simp (disch := decide) only [u,enterPermute_other,m74,m73,m72,m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · simp (disch := decide) only [u,enterPermute_other,m74,m73,m72,m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · simp (disch := decide) only [u,enterPermute_other,m74,m73,m72,m71,m70,m69,m68,m67,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  · rw [mem]; exact lo
  · rw [mem]; simpa [Call.rangePtr,BitVec.add_assoc] using hi

end Libp2p.FanoutMaintain.RISCV64
