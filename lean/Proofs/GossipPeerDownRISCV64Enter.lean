import Proofs.HeapFreeRISCV64Equal
import Proofs.GossipPeerDownRISCV64View
import Proofs.GossipPeerDownRISCV64Branch
import Proofs.GossipPeerDownRISCV64Begin
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

theorem localInput (e : Boundary c p s) {x y : Word} (w : c.localWord x)
    (k : c.a.input y) (v : Word) :
    loadWord p (storeWord p t x v) y = loadWord p t y := by
  have ne : y ≠ x := by
    intro eq
    have h := e.inFrame x w 0 (by decide)
    have ht := (e.independent _ (.inl h)).2
    apply ht
    exact e.geometry.withinInput y k _ ⟨0,by decide,by rw [eq]⟩
  rw [loadStore e (.inl w) ⟨rfl,.inr (.inr k)⟩,writeView,if_neg ne]

structure Entered (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  pc : t.regs.get? .PC = some (c.base-3184)
  ra : t.regs.get? .x1 = some (c.base+60)
  sp : t.regs.get? .x2 = some c.frame
  state : t.regs.get? .x10 = some c.a.state
  req : t.regs.get? .x11 = some c.a.request
  ctl : controls t = controls s

def spills (c : Call) (p : Mapping) (s : Machine) := (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p (saved c p s) (c.frame+8) (c.a.time)) (c.frame+16) (c.a.scoring)) (c.frame+24) (word c.a.q.rows.length)) (c.frame+32) (c.a.cell)) (c.frame+40) (c.a.topic))

theorem enter (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (lead c) u ∧ Entered c p s u ∧
      u.mem = (spills c p s).mem := by
  obtain ⟨t,init,⟨l2,sp,mem,ctl⟩,state,req⟩ := beginCall e
  let m2 := t
  have p2_11 : m2.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ex2 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 2 m2) _ (.Regidx 11) (.Regidx 5) .ADDI (c.a.request) 8
    (reg11 _ _ ((prepare_read (by decide)).trans p2_11)) (put5 _ _)
  let m3 := advanceRegister c.base 2 m2 .x5 (c.a.time)
  obtain ⟨h2,l3⟩ := l2.writeReg (j:=3) e .x5 (c.a.time) rfl (by decide) rfl ex2
  have r2 : Recorded c (event c.base 2) m2 m3 := h2.recorded rfl
  have p3_2 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have p3_5 : m3.regs.get? .x5 = some (c.a.time) := by
    simp (disch := decide) only [m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok3 : c.writable (c.frame+8) := (.inl (.inl rfl))
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+8) (c.a.time)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (ptr:=c.frame) (a:=c.frame+8) (word:=c.a.time) e
    (.Regidx 5) (.Regidx 2) 8 rfl ok3 (alignWrite e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p3_2)) (reg5 _ _ ((prepare_read (by decide)).trans p3_5)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+8,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p3_2]; rfl
  have p4_10 : m4.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ex4 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 4 m4) _ (.Regidx 10) (.Regidx 5) .ADDI (c.a.state) 920
    (reg10 _ _ ((prepare_read (by decide)).trans p4_10)) (put5 _ _)
  let m5 := advanceRegister c.base 4 m4 .x5 (c.a.scoring)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x5 (c.a.scoring) rfl (by decide) rfl ex4
  have r4 : Recorded c (event c.base 4) m4 m5 := h4.recorded rfl
  have p5_2 : m5.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have p5_5 : m5.regs.get? .x5 = some (c.a.scoring) := by
    simp (disch := decide) only [m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok5 : c.writable (c.frame+16) := (.inl (.inr (.inl rfl)))
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+16) (c.a.scoring)
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.scoring) e
    (.Regidx 5) (.Regidx 2) 16 rfl ok5 (alignWrite e ok5) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p5_2)) (reg5 _ _ ((prepare_read (by decide)).trans p5_5)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame+16,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p5_2]; rfl
  have p6_11 : m6.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok6 : c.readable (c.a.request+16) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩
  have value6 : loadWord p m6 (c.a.request+16) = word c.a.q.rows.length := by
    rw [sameRead p (show m6.mem = (storeWord p (storeWord p t (c.frame+8) (c.a.time)) (c.frame+16) (c.a.scoring)).mem from rfl)]
    rw [localInput e (.inr (.inl rfl)) (.inr (.inr (.inl rfl)))]
    rw [localInput e (.inl rfl) (.inr (.inr (.inl rfl)))]
    rw [sameRead p mem,saved,localInput e (.inr (.inr (.inr (.inr (.inr rfl))))) (.inr (.inr (.inl rfl)))]
    exact e.inputs.count
  let m7 := advanceRegister c.base 6 m6 .x5 (word c.a.q.rows.length)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.a.request) (a:=c.a.request+16) (word:=word c.a.q.rows.length) e
    (.Regidx 11) (.Regidx 5) 16 .x5 id rfl ok6 (e.aligned _ ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p6_11)) value6 put5 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.a.request+16,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p6_11]; rfl
  have p7_2 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have p7_5 : m7.regs.get? .x5 = some (word c.a.q.rows.length) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok7 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inl rfl))))
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+24) (word c.a.q.rows.length)
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (ptr:=c.frame) (a:=c.frame+24) (word:=word c.a.q.rows.length) e
    (.Regidx 5) (.Regidx 2) 24 rfl ok7 (alignWrite e ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7_2)) (reg5 _ _ ((prepare_read (by decide)).trans p7_5)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+24,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p7_2]; rfl
  have p8_11 : m8.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok8 : c.readable (c.a.request+24) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩
  have value8 : loadWord p m8 (c.a.request+24) = word c.a.q.cellOffset := by
    rw [sameRead p (show m8.mem = (storeWord p (storeWord p (storeWord p t (c.frame+8) (c.a.time)) (c.frame+16) (c.a.scoring)) (c.frame+24) (word c.a.q.rows.length)).mem from rfl)]
    rw [localInput e (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inl rfl))))]
    rw [localInput e (.inr (.inl rfl)) (.inr (.inr (.inr (.inl rfl))))]
    rw [localInput e (.inl rfl) (.inr (.inr (.inr (.inl rfl))))]
    rw [sameRead p mem,saved,localInput e (.inr (.inr (.inr (.inr (.inr rfl))))) (.inr (.inr (.inr (.inl rfl))))]
    exact e.inputs.cell
  let m9 := advanceRegister c.base 8 m8 .x5 (word c.a.q.cellOffset)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.a.request) (a:=c.a.request+24) (word:=word c.a.q.cellOffset) e
    (.Regidx 11) (.Regidx 5) 24 .x5 id rfl ok8 (e.aligned _ ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p8_11)) value8 put5 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.a.request+24,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map fun a => (a+24#64,8)) = _
    rw [p8_11]; rfl
  have p9_10 : m9.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have p9_5 : m9.regs.get? .x5 = some (word c.a.q.cellOffset) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ex9 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 9 m9) _ (.Regidx 10) (.Regidx 5) (.Regidx 5) .ADD (c.a.state) (word c.a.q.cellOffset)
    (reg10 _ _ ((prepare_read (by decide)).trans p9_10)) (reg5 _ _ ((prepare_read (by decide)).trans p9_5)) (put5 _ _)
  let m10 := advanceRegister c.base 9 m9 .x5 (c.a.cell)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x5 (c.a.cell) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have p10_2 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have p10_5 : m10.regs.get? .x5 = some (c.a.cell) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok10 : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  let m11 := storeAdvanced p c.base 10 m10 (c.frame+32) (c.a.cell)
  obtain ⟨h10,l11⟩ := l10.store (j:=11) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cell) e
    (.Regidx 5) (.Regidx 2) 32 rfl ok10 (alignWrite e ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p10_2)) (reg5 _ _ ((prepare_read (by decide)).trans p10_5)) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+32,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p10_2]; rfl
  have p11_11 : m11.regs.get? .x11 = some (c.a.request) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok11 : c.readable (c.a.request+32) 8 := ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inr rfl)))))⟩
  have value11 : loadWord p m11 (c.a.request+32) = word c.a.q.topicOffset := by
    rw [sameRead p (show m11.mem = (storeWord p (storeWord p (storeWord p (storeWord p t (c.frame+8) (c.a.time)) (c.frame+16) (c.a.scoring)) (c.frame+24) (word c.a.q.rows.length)) (c.frame+32) (c.a.cell)).mem from rfl)]
    rw [localInput e (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr rfl))))]
    rw [localInput e (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inr rfl))))]
    rw [localInput e (.inr (.inl rfl)) (.inr (.inr (.inr (.inr rfl))))]
    rw [localInput e (.inl rfl) (.inr (.inr (.inr (.inr rfl))))]
    rw [sameRead p mem,saved,localInput e (.inr (.inr (.inr (.inr (.inr rfl))))) (.inr (.inr (.inr (.inr rfl))))]
    exact e.inputs.topic
  let m12 := advanceRegister c.base 11 m11 .x5 (word c.a.q.topicOffset)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.a.request) (a:=c.a.request+32) (word:=word c.a.q.topicOffset) e
    (.Regidx 11) (.Regidx 5) 32 .x5 id rfl ok11 (e.aligned _ ok11) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p11_11)) value11 put5 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.a.request+32,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x11).map fun a => (a+32#64,8)) = _
    rw [p11_11]; rfl
  have p12_10 : m12.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have p12_5 : m12.regs.get? .x5 = some (word c.a.q.topicOffset) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ex12 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 12 m12) _ (.Regidx 10) (.Regidx 5) (.Regidx 5) .ADD (c.a.state) (word c.a.q.topicOffset)
    (reg10 _ _ ((prepare_read (by decide)).trans p12_10)) (reg5 _ _ ((prepare_read (by decide)).trans p12_5)) (put5 _ _)
  let m13 := advanceRegister c.base 12 m12 .x5 (c.a.topic)
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x5 (c.a.topic) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have p13_2 : m13.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have p13_5 : m13.regs.get? .x5 = some (c.a.topic) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req]
  have ok13 : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  let m14 := storeAdvanced p c.base 13 m13 (c.frame+40) (c.a.topic)
  obtain ⟨h13,l14⟩ := l13.store (j:=14) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.topic) e
    (.Regidx 5) (.Regidx 2) 40 rfl ok13 (alignWrite e ok13) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p13_2)) (reg5 _ _ ((prepare_read (by decide)).trans p13_5)) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+40,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p13_2]; rfl
  obtain ⟨jump,stable⟩ := transferDrop e l14
  have r14 : Recorded c (event c.base 14) m14 (enterDrop c.base m14) := jump.recorded rfl
  refine ⟨_,init.append (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r14 (.done _)))))))))))))),⟨stable,read_put _ _ _,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [enterDrop,read_put_other _ _ _ _ (by decide),read_put,linkDrop]
  · simp (disch := decide) only [enterDrop_other,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp]
  · simp (disch := decide) only [enterDrop_other,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,state]
  · simp (disch := decide) only [enterDrop_other,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,req]
  · rw [← ctl]; simp (disch := decide) only [controls,enterDrop_other,m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,advance_known,advance_other,store_other,redirected,proceeded,sp]
  · change (storeWord p (storeWord p (storeWord p (storeWord p (storeWord p t
        (c.frame+8) c.a.time) (c.frame+16) c.a.scoring) (c.frame+24) (word c.a.q.rows.length))
        (c.frame+32) c.a.cell) (c.frame+40) c.a.topic).mem = _
    unfold spills storeWord
    repeat apply VarintLength.RISCV64.patchWord_mem_congr
    exact mem

end Libp2p.GossipPeerDown.RISCV64
