import Proofs.FanoutMaintainExpired
import Proofs.FanoutMaintainRISCV64Active
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem redirectedSame {t : Machine} (h : Same c p s t) : Same c p s (redirect c.base 24 28 t) := h

theorem redirectedView (t : Machine) : view p (redirect c.base 24 28 t) = view p t := rfl

theorem expire (e : Boundary c p s) (h : Entered c p s t) (old : expired c.a.q) :
    ∃ u, Segment c.base c.caller t (expireEvents c ++ if release c.a.q then releaseEvents c else []) u ∧ Filtered c p s u := by
  have pc := h.ipAt
  rw [if_pos old] at pc
  have w : c.a.edit c.a.transfer := .inr (.inr (.inl rfl))
  have top : c.a.edit c.a.topic := .inl rfl
  have loc : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have degree : goal c.a.q = 0 := if_pos old
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.stable,loaded e h.frame,pc⟩
  have p17_12 : m17.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.topic]
  have ok17 : c.writable (c.a.transfer) := (.inr w)
  let m18 := storeAdvanced p c.base 17 m17 (c.a.transfer) (0#64)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (ptr:=c.a.transfer) (a:=c.a.transfer) (word:=0#64) e
    (.Regidx 0) (.Regidx 12) 0 rfl ok17 (e.writeAligned _ ok17) (by change c.a.transfer + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p17_12)) rfl rfl
  have r17 : Recorded c (event c.base 17 (some (c.a.transfer,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p17_12]; simp
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.transfer,h.topic]
  have ok18 : c.writable (c.frame+56) := (.inl loc)
  let m19 := storeAdvanced p c.base 18 m18 (c.frame+56) (0#64)
  obtain ⟨h18,l19⟩ := l18.store (j:=19) (ptr:=c.frame) (a:=c.frame+56) (word:=0#64) e
    (.Regidx 0) (.Regidx 2) 56 rfl ok18 (e.writeAligned _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) rfl rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+56,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p18_2]; rfl
  have f18 : Same c p s m18 := store_frame (t:=t) (b:=c.base) (i:=17) (v:=0) e h.frame ok17
  have f19 : Same c p s m19 := store_frame (t:=m18) (b:=c.base) (i:=18) (v:=0) e f18 ok18
  have state : Stale c.a (view p m19) := by
    simp only [m19,m18,store_view e]
    exact stale e.geometry h.fresh old fun y hy => e.stackApart y (e.slot _ loc _ hy)
  have saved : Slots c s (view p m19) (goal c.a.q) := by
    simp only [m19,m18,store_view e,degree]
    exact (h.saved.edit e w 0).adjust e 0
  have top19 : m19.regs.get? .x14 = some c.a.topic := by
    simp (disch := decide) only [m19,m18,m17,store_other,h.topic]
  have p19_14 : m19.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,redirected,proceeded,top19]
  have ok19 : c.access (c.a.topic+8) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value19 : loadWord p m19 (c.a.topic+8) = c.a.q.flags := by
    rw [readView];exact state.flags
  let m20 := advanceRegister c.base 19 m19 .x5 (c.a.q.flags)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.a.topic) (a:=c.a.topic+8) (word:=c.a.q.flags) e
    (.Regidx 14) (.Regidx 5) 8 .x5 id rfl ok19 (e.readAligned _ _ ok19) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p19_14)) value19 put5 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.a.topic+8,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p19_14]; rfl
  have p20_14 : m20.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,top19]
  have ok20 : c.access (c.a.topic+312) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value20 : loadWord p m20 (c.a.topic+312) = c.a.q.peers := by
    rw [readView];exact state.peers
  let m21 := advanceRegister c.base 20 m20 .x6 (c.a.q.peers)
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.a.topic) (a:=c.a.topic+312) (word:=c.a.q.peers) e
    (.Regidx 14) (.Regidx 6) 312 .x6 id rfl ok20 (e.readAligned _ _ ok20) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p20_14)) value20 put6 rfl (by decide) rfl
  have r20 : Recorded c (event c.base 20 (some (c.a.topic+312,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x14).map fun a => (a+312#64,8)) = _
    rw [p20_14]; rfl
  have p21_5 : m21.regs.get? .x5 = some (c.a.q.flags) := by
    simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,top19]
  have p21_6 : m21.regs.get? .x6 = some (c.a.q.peers) := by
    simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,top19]
  have ex21 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 21 m21) _ (.Regidx 5) (.Regidx 6) (.Regidx 5) .OR (c.a.q.flags) (c.a.q.peers)
    (reg5 _ _ ((prepare_read (by decide)).trans p21_5)) (reg6 _ _ ((prepare_read (by decide)).trans p21_6)) (put5 _ _)
  let m22 := advanceRegister c.base 21 m21 .x5 (c.a.q.flags ||| c.a.q.peers)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x5 (c.a.q.flags ||| c.a.q.peers) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have p22_14 : m22.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,top19]
  have ok22 : c.access (c.a.topic+288) 8 := (.inl ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
  have value22 : loadWord p m22 (c.a.topic+288) = c.a.q.mesh := by
    rw [readView];exact state.mesh
  let m23 := advanceRegister c.base 22 m22 .x6 (c.a.q.mesh)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.a.topic) (a:=c.a.topic+288) (word:=c.a.q.mesh) e
    (.Regidx 14) (.Regidx 6) 288 .x6 id rfl ok22 (e.readAligned _ _ ok22) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p22_14)) value22 put6 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.a.topic+288,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x14).map fun a => (a+288#64,8)) = _
    rw [p22_14]; rfl
  have p23_5 : m23.regs.get? .x5 = some (c.a.q.flags ||| c.a.q.peers) := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,top19]
  have p23_6 : m23.regs.get? .x6 = some (c.a.q.mesh) := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,top19]
  have ex23 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 23 m23) _ (.Regidx 5) (.Regidx 6) (.Regidx 5) .OR (c.a.q.flags ||| c.a.q.peers) (c.a.q.mesh)
    (reg5 _ _ ((prepare_read (by decide)).trans p23_5)) (reg6 _ _ ((prepare_read (by decide)).trans p23_6)) (put5 _ _)
  let m24 := advanceRegister c.base 23 m23 .x5 (c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x5 (c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have lhs : m24.regs.get? .x5 = some (c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh) := by
    simp (disch := decide) only [m24,advance_known]
  have run := (stepBranch (j:=28) (k:=25) e l24 16 (.Regidx 5) (.Regidx 0)
    .BNE (c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh) 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans lhs)) rfl).1
  have fr : Same c p s m24 := f19
  have top24 : m24.regs.get? .x14 = some c.a.topic := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,advance_other,top19]
  have data := state.data
  by_cases free : release c.a.q
  · rw [if_pos free] at data ⊢
    have cond : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh) 0#64 = false := by
      unfold release at free
      simp [BehaviourPenalty.RISCV64.branchTaken,free]
    rw [cond,if_neg (by decide)] at run
    obtain ⟨edge,l25⟩ := l24.fall (j:=25) e rfl run
    let m25 := proceed c.base 24 m24
    have r24 : Recorded c (event c.base 24) m24 m25 := edge.recorded rfl
    have p25_14 : m25.regs.get? .x14 = some (c.a.topic) := by
      simp (disch := decide) only [m25,advance_known,advance_other,store_other,redirected,proceeded,top24]
    have ok25 : c.writable (c.a.topic) := (.inr top)
    let m26 := storeAdvanced p c.base 25 m25 (c.a.topic) (0#64)
    obtain ⟨h25,l26⟩ := l25.store (j:=26) (ptr:=c.a.topic) (a:=c.a.topic) (word:=0#64) e
      (.Regidx 0) (.Regidx 14) 0 rfl ok25 (e.writeAligned _ ok25) (by change c.a.topic + 0#64 = _; simp)
      (reg14 _ _ ((prepare_read (by decide)).trans p25_14)) rfl rfl
    have r25 : Recorded c (event c.base 25 (some (c.a.topic,8))) m25 m26 := by
      apply h25.recorded
      change event c.base 25 ((m25.regs.get? .x14).map fun a => (a+0#64,8)) = _
      rw [p25_14]; simp
    obtain ⟨jump,live⟩ := stepJump (j:=28) e l26 8 rfl rfl
    have frame : Same c p s m26 := store_frame (t:=m25) (b:=c.base) (i:=25) (v:=0) e fr ok25
    have mem : view p m26 = (view p m19).write64 c.a.topic 0 := by
      unfold m26
      rw [store_view e]
      rfl
    refine ⟨redirect c.base 26 28 m26,(r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (jump.recorded (data:=none) rfl (.done _))))))))))),
      ⟨⟨⟨live.stable,frame,?_⟩,live.pc,?_⟩,?_⟩⟩
    · change Slots c s (view p m26) _
      rw [mem]
      exact saved.edit e top _
    · simp (disch := decide) only [m26,m25,redirected,store_other,proceeded,m24,m23,m22,m21,m20,m19,m18,m17,advance_other,h.stack]
    · change Pending c.a (view p m26)
      rw [mem]
      exact data
  · rw [if_neg free] at data ⊢
    have cond : BehaviourPenalty.RISCV64.branchTaken .BNE (c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh) 0#64 = true := by
      change c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh ≠ 0#64 at free
      simp [BehaviourPenalty.RISCV64.branchTaken,free,-BitVec.or_eq_zero_iff]
    rw [cond,if_pos rfl] at run
    obtain ⟨edge,live⟩ := l24.taken (j:=28) e run
    refine ⟨redirect c.base 24 28 m24,(r17 (r18 (r19 (r20 (r21 (r22 (r23 (edge.recorded (data:=none) rfl (.done _))))))))),
      ⟨⟨⟨live.stable,redirectedSame (t:=m24) fr,?_⟩,live.pc,?_⟩,?_⟩⟩
    · simp only [redirectedView,m24,m23,m22,m21,m20,kept_view];exact saved
    · simp (disch := decide) only [redirected,m24,m23,m22,m21,m20,m19,m18,m17,advance_other,store_other,h.stack]
    · simp only [redirectedView,m24,m23,m22,m21,m20,kept_view];exact data

end Libp2p.FanoutMaintain.RISCV64
