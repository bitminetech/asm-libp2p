import Proofs.FanoutMaintainRISCV64Full
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure Entered (c : Call) (p : Mapping) (s t : Machine) : Prop extends At c p s t (if expired c.a.q then c.base+68 else c.base+108) c.a.q.degree where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  topic : t.regs.get? .x14 = some c.a.topic
  fresh : Inputs c.a (view p t).read64 (view p t).read32 (view p t).read8


private theorem testAge (e : Boundary c p s) (m12 : Machine) (l12 : Live c p s m12 12)
    (f12 : Same c p s m12) (u12 : Untouched c.a (view p s) (view p m12))
    (slots : Slots c s (view p m12) c.a.q.degree)
    (inputs : Inputs c.a (view p s).read64 (view p s).read32 (view p s).read8)
    (sp : m12.regs.get? .x2 = some c.frame)
    (arg10 : m12.regs.get? .x10 = some c.a.peers)
    (arg11 : m12.regs.get? .x11 = some c.a.column)
    (arg12 : m12.regs.get? .x12 = some c.a.transfer)
    (arg13 : m12.regs.get? .x13 = some c.a.list)
    (arg14 : m12.regs.get? .x14 = some c.a.topic) :
    ∃ t, Segment c.base c.caller m12 ((leadEvents c).drop 12) t ∧ Entered c p s t := by
  have fresh := u12.inputs e.geometry inputs
  have p12_12 : m12.regs.get? .x12 = some (c.a.transfer) := arg12
  have ok12 : c.access (c.a.transfer+40) 8 := (.inl ⟨rfl,.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
  have value12 : loadWord p m12 (c.a.transfer+40) = c.a.q.now := by
    rw [readView];exact fresh.header.1.2.2.2.2.2
  let m13 := advanceRegister c.base 12 m12 .x5 (c.a.q.now)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.a.transfer) (a:=c.a.transfer+40) (word:=c.a.q.now) e
    (.Regidx 12) (.Regidx 5) 40 .x5 id rfl ok12 (e.readAligned _ _ ok12) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p12_12)) value12 put5 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.a.transfer+40,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x12).map fun a => (a+40#64,8)) = _
    rw [p12_12]; rfl
  have p13_14 : m13.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,sp,arg10,arg11,arg12,arg13,arg14]
  have ok13 : c.access (c.a.topic+304) 8 := (.inl ⟨rfl,.inr (.inr (.inr (.inl rfl)))⟩)
  have value13 : loadWord p m13 (c.a.topic+304) = c.a.q.last := by
    simp only [readView,m13,kept_view];exact fresh.topic.2.2.2.1
  let m14 := advanceRegister c.base 13 m13 .x6 (c.a.q.last)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.a.topic) (a:=c.a.topic+304) (word:=c.a.q.last) e
    (.Regidx 14) (.Regidx 6) 304 .x6 id rfl ok13 (e.readAligned _ _ ok13) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p13_14)) value13 put6 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.a.topic+304,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x14).map fun a => (a+304#64,8)) = _
    rw [p13_14]; rfl
  have p14_5 : m14.regs.get? .x5 = some (c.a.q.now) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,sp,arg10,arg11,arg12,arg13,arg14]
  have p14_6 : m14.regs.get? .x6 = some (c.a.q.last) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,sp,arg10,arg11,arg12,arg13,arg14]
  have ex14 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 14 m14) _ (.Regidx 5) (.Regidx 6) (.Regidx 5) .SUB (c.a.q.now) (c.a.q.last)
    (reg5 _ _ ((prepare_read (by decide)).trans p14_5)) (reg6 _ _ ((prepare_read (by decide)).trans p14_6)) (put5 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult] at ex14
  let m15 := advanceRegister c.base 14 m14 .x5 (c.a.q.now-c.a.q.last)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x5 (c.a.q.now-c.a.q.last) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_12 : m15.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,sp,arg10,arg11,arg12,arg13,arg14]
  have ok15 : c.access (c.a.transfer+56) 8 := (.inl ⟨rfl,.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))⟩)
  have value15 : loadWord p m15 (c.a.transfer+56) = c.a.q.ttl := by
    simp only [readView,m15,m14,m13,kept_view];exact fresh.header.2.2
  let m16 := advanceRegister c.base 15 m15 .x6 (c.a.q.ttl)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.a.transfer) (a:=c.a.transfer+56) (word:=c.a.q.ttl) e
    (.Regidx 12) (.Regidx 6) 56 .x6 id rfl ok15 (e.readAligned _ _ ok15) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p15_12)) value15 put6 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.a.transfer+56,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x12).map fun a => (a+56#64,8)) = _
    rw [p15_12]; rfl
  have elapsed : m16.regs.get? .x5 = some (c.a.q.now-c.a.q.last) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other]
  have ttl : m16.regs.get? .x6 = some c.a.q.ttl := by simp (disch := decide) only [m16,advance_known]
  have run := (stepBranch (j:=27) (k:=17) e l16 44 (.Regidx 6) (.Regidx 5)
    .BGEU c.a.q.ttl (c.a.q.now-c.a.q.last) rfl rfl rfl
    (reg6 _ _ ((prepare_read (by decide)).trans ttl)) (reg5 _ _ ((prepare_read (by decide)).trans elapsed))).1
  rw [carry] at run
  have br : expired c.a.q ↔ ¬ (c.a.q.now-c.a.q.last).toNat ≤ c.a.q.ttl.toNat := Nat.not_le.symm
  by_cases old : expired c.a.q
  · rw [if_neg (fun h => br.mp old (of_decide_eq_true h))] at run
    obtain ⟨edge,live⟩ := l16.fall (j:=17) e rfl run
    refine ⟨_,(r12 (r13 (r14 (r15 (edge.recorded (data:=none) rfl (.done _)))))),
      ⟨⟨⟨live.stable,f12,slots⟩,?_,?_⟩,?_,?_,?_,?_,?_,fresh⟩⟩
    · rw [if_pos old]
      exact live.pc
    all_goals simp (disch := decide) only [m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,sp,arg10,arg11,arg12,arg13,arg14,e.peers,e.column,e.transfer,e.list,e.topic]
  · rw [if_pos (decide_eq_true (Nat.le_of_not_lt old))] at run
    obtain ⟨edge,live⟩ := l16.taken (j:=27) e run
    refine ⟨_,(r12 (r13 (r14 (r15 (edge.recorded (data:=none) rfl (.done _)))))),
      ⟨⟨⟨live.stable,f12,slots⟩,?_,?_⟩,?_,?_,?_,?_,?_,fresh⟩⟩
    · rw [if_neg old]
      exact live.pc
    all_goals simp (disch := decide) only [m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,sp,arg10,arg11,arg12,arg13,arg14,e.peers,e.column,e.transfer,e.list,e.topic]

set_option maxHeartbeats 3300000
theorem enter (e : Boundary c p s) :
    ∃ t, Segment c.base c.caller s (leadEvents c) t ∧ Entered c p s t := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero,e.pc]
  have l : Live c p s s 0 := ⟨Stable.refl e,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-96#12) input
  have adjust : c.stack + (-96#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨h,l1⟩ := l.writeReg (j:=1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := h.recorded rfl
  have sp : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have link : m1.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m1,advance_other,e.returnPtr]
  have arg10 : m1.regs.get? .x10 = some c.a.peers := by
    simp (disch := decide) only [m1,advance_other,e.peers]
  have arg11 : m1.regs.get? .x11 = some c.a.column := by
    simp (disch := decide) only [m1,advance_other,e.column]
  have arg12 : m1.regs.get? .x12 = some c.a.transfer := by
    simp (disch := decide) only [m1,advance_other,e.transfer]
  have arg13 : m1.regs.get? .x13 = some c.a.list := by
    simp (disch := decide) only [m1,advance_other,e.list]
  have arg14 : m1.regs.get? .x14 = some c.a.topic := by
    simp (disch := decide) only [m1,advance_other,e.topic]
  have arg15 : m1.regs.get? .x15 = some c.a.drbg := by
    simp (disch := decide) only [m1,advance_other,e.drbg]
  have u1 : Untouched c.a (view p s) (view p m1) := fun _ _ => rfl
  have f1 : Same c p s m1 := fun _ _ _ => rfl
  have inputs : Inputs c.a (view p s).read64 (view p s).read32 (view p s).read8 := by
    rw [← show loadWord p s = (view p s).read64 from funext (readView _ _),
      ← show loadPeer p s = (view p s).read32 from funext (peerView _ _)]
    exact e.inputs
  have p1_2 : m1.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p1_1 : m1.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok1 : c.writable (c.frame+88) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
  let m2 := storeAdvanced p c.base 1 m1 (c.frame+88) (c.caller)
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (ptr:=c.frame) (a:=c.frame+88) (word:=c.caller) e
    (.Regidx 1) (.Regidx 2) 88 rfl ok1 (e.writeAligned _ ok1) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p1_2)) (read_x1 _ _ ((prepare_read (by decide)).trans p1_1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+88,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p1_2]; rfl
  have f2 : Same c p s m2 := f1.store e ok1 _
  have u2 : Untouched c.a (view p s) (view p m2) := by
    simp only [m2,store_view e]
    exact u1.trans (localUntouched (x := c.frame+88) e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) _)
  have p2_2 : m2.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p2_10 : m2.regs.get? .x10 = some (c.a.peers) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok2 : c.writable (c.frame) := (.inl (.inl rfl))
  let m3 := storeAdvanced p c.base 2 m2 (c.frame) (c.a.peers)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (ptr:=c.frame) (a:=c.frame) (word:=c.a.peers) e
    (.Regidx 10) (.Regidx 2) 0 rfl ok2 (e.writeAligned _ ok2) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p2_2)) (reg10 _ _ ((prepare_read (by decide)).trans p2_10)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p2_2]; simp
  have f3 : Same c p s m3 := f2.store e ok2 _
  have u3 : Untouched c.a (view p s) (view p m3) := by
    simp only [m3,store_view e]
    exact u2.trans (localUntouched (x := c.frame) e _ (.inl rfl) _)
  have p3_2 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p3_11 : m3.regs.get? .x11 = some (c.a.column) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok3 : c.writable (c.frame+8) := (.inl (.inr (.inl rfl)))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+8) (c.a.column)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (ptr:=c.frame) (a:=c.frame+8) (word:=c.a.column) e
    (.Regidx 11) (.Regidx 2) 8 rfl ok3 (e.writeAligned _ ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3_2)) (reg11 _ _ ((prepare_read (by decide)).trans p3_11)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+8,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p3_2]; rfl
  have f4 : Same c p s m4 := f3.store e ok3 _
  have u4 : Untouched c.a (view p s) (view p m4) := by
    simp only [m4,store_view e]
    exact u3.trans (localUntouched (x := c.frame+8) e _ (.inr (.inl rfl)) _)
  have p4_2 : m4.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p4_12 : m4.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok4 : c.writable (c.frame+16) := (.inl (.inr (.inr (.inl rfl))))
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+16) (c.a.transfer)
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.transfer) e
    (.Regidx 12) (.Regidx 2) 16 rfl ok4 (e.writeAligned _ ok4) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p4_2)) (reg12 _ _ ((prepare_read (by decide)).trans p4_12)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+16,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p4_2]; rfl
  have f5 : Same c p s m5 := f4.store e ok4 _
  have u5 : Untouched c.a (view p s) (view p m5) := by
    simp only [m5,store_view e]
    exact u4.trans (localUntouched (x := c.frame+16) e _ (.inr (.inr (.inl rfl))) _)
  have p5_2 : m5.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p5_13 : m5.regs.get? .x13 = some (c.a.list) := by
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok5 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+24) (c.a.list)
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.list) e
    (.Regidx 13) (.Regidx 2) 24 rfl ok5 (e.writeAligned _ ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p5_2)) (reg13 _ _ ((prepare_read (by decide)).trans p5_13)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+24,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p5_2]; rfl
  have f6 : Same c p s m6 := f5.store e ok5 _
  have u6 : Untouched c.a (view p s) (view p m6) := by
    simp only [m6,store_view e]
    exact u5.trans (localUntouched (x := c.frame+24) e _ (.inr (.inr (.inr (.inl rfl)))) _)
  have p6_2 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p6_14 : m6.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok6 : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+32) (c.a.topic)
  obtain ⟨h6,l7⟩ := l6.store (j:=7) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.topic) e
    (.Regidx 14) (.Regidx 2) 32 rfl ok6 (e.writeAligned _ ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p6_2)) (reg14 _ _ ((prepare_read (by decide)).trans p6_14)) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+32,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p6_2]; rfl
  have f7 : Same c p s m7 := f6.store e ok6 _
  have u7 : Untouched c.a (view p s) (view p m7) := by
    simp only [m7,store_view e]
    exact u6.trans (localUntouched (x := c.frame+32) e _ (.inr (.inr (.inr (.inr (.inl rfl))))) _)
  have p7_2 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p7_15 : m7.regs.get? .x15 = some (c.a.drbg) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok7 : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+40) (c.a.drbg)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.drbg) e
    (.Regidx 15) (.Regidx 2) 40 rfl ok7 (e.writeAligned _ ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7_2)) (reg15 _ _ ((prepare_read (by decide)).trans p7_15)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+40,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p7_2]; rfl
  have f8 : Same c p s m8 := f7.store e ok7 _
  have u8 : Untouched c.a (view p s) (view p m8) := by
    simp only [m8,store_view e]
    exact u7.trans (localUntouched (x := c.frame+40) e _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) _)
  have p8_12 : m8.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok8 : c.access (c.a.transfer) 8 := (.inl ⟨rfl,.inr (.inl (.inl rfl))⟩)
  have value8 : loadWord p m8 (c.a.transfer) = word c.a.q.count := by
    rw [readView]
    have h := u8.buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (Unchanged.whole (fun _ hx => h _ (hx.within (by decide)))).trans (show (view p s).read64 (c.a.transfer) = word c.a.q.count from by rw [← readView];exact e.inputs.header.1.1)
  let m9 := advanceRegister c.base 8 m8 .x5 (word c.a.q.count)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.a.transfer) (a:=c.a.transfer) (word:=word c.a.q.count) e
    (.Regidx 12) (.Regidx 5) 0 .x5 id rfl ok8 (e.readAligned _ _ ok8) (by change c.a.transfer + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p8_12)) value8 put5 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.a.transfer,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p8_12]; simp
  have f9 : Same c p s m9 := f8
  have u9 : Untouched c.a (view p s) (view p m9) := by rw [show view p m9 = view p m8 from kept_view _ _ _ _ _];exact u8
  have p9_2 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p9_5 : m9.regs.get? .x5 = some (word c.a.q.count) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok9 : c.writable (c.frame+48) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let m10 := storeAdvanced p c.base 9 m9 (c.frame+48) (word c.a.q.count)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (ptr:=c.frame) (a:=c.frame+48) (word:=word c.a.q.count) e
    (.Regidx 5) (.Regidx 2) 48 rfl ok9 (e.writeAligned _ ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p9_2)) (reg5 _ _ ((prepare_read (by decide)).trans p9_5)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+48,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p9_2]; rfl
  have f10 : Same c p s m10 := f9.store e ok9 _
  have u10 : Untouched c.a (view p s) (view p m10) := by
    simp only [m10,store_view e]
    exact u9.trans (localUntouched (x := c.frame+48) e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) _)
  have p10_12 : m10.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok10 : c.access (c.a.transfer+48) 8 := (.inl ⟨rfl,.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
  have value10 : loadWord p m10 (c.a.transfer+48) = word c.a.q.degree := by
    rw [readView]
    have h := u10.buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (h.part (i := 48) (by decide)).whole.trans (show (view p s).read64 (c.a.transfer+48) = word c.a.q.degree from by rw [← readView];exact e.inputs.header.2.1)
  let m11 := advanceRegister c.base 10 m10 .x5 (word c.a.q.degree)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.a.transfer) (a:=c.a.transfer+48) (word:=word c.a.q.degree) e
    (.Regidx 12) (.Regidx 5) 48 .x5 id rfl ok10 (e.readAligned _ _ ok10) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p10_12)) value10 put5 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.a.transfer+48,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x12).map fun a => (a+48#64,8)) = _
    rw [p10_12]; rfl
  have f11 : Same c p s m11 := f10
  have u11 : Untouched c.a (view p s) (view p m11) := by rw [show view p m11 = view p m10 from kept_view _ _ _ _ _];exact u10
  have p11_2 : m11.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have p11_5 : m11.regs.get? .x5 = some (word c.a.q.degree) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,link,arg10,arg11,arg12,arg13,arg14,arg15]
  have ok11 : c.writable (c.frame+56) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let m12 := storeAdvanced p c.base 11 m11 (c.frame+56) (word c.a.q.degree)
  obtain ⟨h11,l12⟩ := l11.store (j:=12) (ptr:=c.frame) (a:=c.frame+56) (word:=word c.a.q.degree) e
    (.Regidx 5) (.Regidx 2) 56 rfl ok11 (e.writeAligned _ ok11) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p11_2)) (reg5 _ _ ((prepare_read (by decide)).trans p11_5)) rfl
  have r11 : Recorded c (event c.base 11 (some (c.frame+56,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p11_2]; rfl
  have f12 : Same c p s m12 := f11.store e ok11 _
  have u12 : Untouched c.a (view p s) (view p m12) := by
    simp only [m12,store_view e]
    exact u11.trans (localUntouched (x := c.frame+56) e _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) _)
  have slots : Slots c s (view p m12) c.a.q.degree := by
    simp only [m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,store_view e,kept_view]
    exact savedWords e _
  have run : Segment c.base c.caller s ((leadEvents c).take 12) m12 :=
    (r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (.done _)))))))))))))
  obtain ⟨t,tail,post⟩ := testAge e m12 l12 f12 u12 slots inputs
    (by simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,sp]) (by simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,arg10]) (by simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,arg11]) (by simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,arg12]) (by simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,arg13]) (by simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,arg14])
  refine ⟨t,?_,post⟩
  simpa using run.append tail

end Libp2p.FanoutMaintain.RISCV64
