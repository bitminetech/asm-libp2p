import Proofs.FanoutMaintainRISCV64Full
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure Filtered (c : Call) (p : Mapping) (s t : Machine) : Prop extends At c p s t (c.base+112) (goal c.a.q) where
  data : Pending c.a (view p t)

structure ClearAt (c : Call) (p : Mapping) (s t : Machine) (j : Nat) : Prop extends At c p s t (c.base+152) (goal c.a.q) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  stride : t.regs.get? .x14 = some (word (c.a.q.stride))
  stop : t.regs.get? .x15 = some (word ((retained c.a.q).length))
  index : t.regs.get? .x5 = some (word (c.a.q.count-j))
  cursor : t.regs.get? .x6 = some (c.a.flags j)
  data : Rebuild c.a (clearedAt c.a.q j) (view p t)

theorem reset (e : Boundary c p s) (h : Filtered c p s t) :
    ∃ u, Segment c.base c.caller t (resetEvents c) u ∧ ClearAt c p s u 0 := by
  have w : c.a.edit (c.a.topic+296) := .inr (.inl rfl)
  have data := Pending.reset e.geometry h.data
  let m28 := t
  have l28 : Live c p s m28 28 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok28 : c.access (c.frame) 8 := (.inl ⟨rfl,(.inl (.inl rfl))⟩)
  have value28 : loadWord p m28 (c.frame) = c.a.peers := by
    rw [readView]; exact h.saved.peers
  let m29 := advanceRegister c.base 28 m28 .x10 (c.a.peers)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame) (word:=c.a.peers) e
    (.Regidx 2) (.Regidx 10) 0 .x10 id rfl ok28 (e.readAligned _ _ ok28) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) value28 put10 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p28_2]; simp
  have p29_2 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok29 : c.access (c.frame+8) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value29 : loadWord p m29 (c.frame+8) = c.a.column := by
    rw [readView]; exact h.saved.column
  let m30 := advanceRegister c.base 29 m29 .x11 (c.a.column)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+8) (word:=c.a.column) e
    (.Regidx 2) (.Regidx 11) 8 .x11 id rfl ok29 (e.readAligned _ _ ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p29_2)) value29 put11 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+8,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p29_2]; rfl
  have p30_2 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok30 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inl rfl))))⟩)
  have value30 : loadWord p m30 (c.frame+16) = c.a.transfer := by
    rw [readView]; exact h.saved.transfer
  let m31 := advanceRegister c.base 30 m30 .x12 (c.a.transfer)
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.transfer) e
    (.Regidx 2) (.Regidx 12) 16 .x12 id rfl ok30 (e.readAligned _ _ ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p30_2)) value30 put12 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+16,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p30_2]; rfl
  have p31_2 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok31 : c.access (c.frame+24) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value31 : loadWord p m31 (c.frame+24) = c.a.list := by
    rw [readView]; exact h.saved.list
  let m32 := advanceRegister c.base 31 m31 .x13 (c.a.list)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.list) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok31 (e.readAligned _ _ ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p31_2)) value31 put13 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+24,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p31_2]; rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok32 : c.access (c.frame+32) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value32 : loadWord p m32 (c.frame+32) = c.a.topic := by
    rw [readView]; exact h.saved.topic
  let m33 := advanceRegister c.base 32 m32 .x14 (c.a.topic)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.topic) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok32 (e.readAligned _ _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) value32 put14 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+32,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p32_2]; rfl
  have p33_12 : m33.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok33 : c.access (c.a.transfer) 8 := (.inl ⟨rfl,(.inr (.inl (.inl rfl)))⟩)
  have value33 : loadWord p m33 (c.a.transfer) = word (retained c.a.q).length := by
    rw [readView]; exact h.data.count
  let m34 := advanceRegister c.base 33 m33 .x15 (word (retained c.a.q).length)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.a.transfer) (a:=c.a.transfer) (word:=word (retained c.a.q).length) e
    (.Regidx 12) (.Regidx 15) 0 .x15 id rfl ok33 (e.readAligned _ _ ok33) (by change c.a.transfer + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p33_12)) value33 put15 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.a.transfer,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p33_12]; simp
  have p34_14 : m34.regs.get? .x14 = some (c.a.topic) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p34_15 : m34.regs.get? .x15 = some (word (retained c.a.q).length) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok34 : c.writable (c.a.topic+296) := (.inr w)
  let m35 := storeAdvanced p c.base 34 m34 (c.a.topic+296) (word (retained c.a.q).length)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (ptr:=c.a.topic) (a:=c.a.topic+296) (word:=word (retained c.a.q).length) e
    (.Regidx 15) (.Regidx 14) 296 rfl ok34 (e.writeAligned _ ok34) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p34_14)) (reg15 _ _ ((prepare_read (by decide)).trans p34_15)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.a.topic+296,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x14).map fun a => (a+296#64,8)) = _
    rw [p34_14]; rfl
  have p35_12 : m35.regs.get? .x12 = some (c.a.transfer) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok35 : c.access (c.a.transfer+8) 8 := (.inl ⟨rfl,(.inr (.inl (.inr (.inl rfl))))⟩)
  have value35 : loadWord p m35 (c.a.transfer+8) = word c.a.q.stride := by
    rw [readView]; unfold m35; rw [store_view e]; exact data.stride
  let m36 := advanceRegister c.base 35 m35 .x14 (word c.a.q.stride)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.a.transfer) (a:=c.a.transfer+8) (word:=word c.a.q.stride) e
    (.Regidx 12) (.Regidx 14) 8 .x14 id rfl ok35 (e.readAligned _ _ ok35) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p35_12)) value35 put14 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.a.transfer+8,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x12).map fun a => (a+8#64,8)) = _
    rw [p35_12]; rfl
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok36 : c.access (c.frame+48) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
  have value36 : loadWord p m36 (c.frame+48) = word c.a.q.count := by
    rw [readView]; change (view p m35).read64 _ = _; unfold m35; rw [store_view e]; exact (h.saved.edit e w _).count
  let m37 := advanceRegister c.base 36 m36 .x5 (word c.a.q.count)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+48) (word:=word c.a.q.count) e
    (.Regidx 2) (.Regidx 5) 48 .x5 id rfl ok36 (e.readAligned _ _ ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) value36 put5 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+48,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p36_2]; rfl
  have p37_11 : m37.regs.get? .x11 = some (c.a.column) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex37 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 37 m37) _ (.Regidx 11) (.Regidx 6) .ADDI (c.a.column) 0
    (reg11 _ _ ((prepare_read (by decide)).trans p37_11)) (put6 _ _)
  have same37 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.column) 0 = c.a.column := by
    change c.a.column + 0#64 = _
    simp
  rw [same37] at ex37
  let m38 := advanceRegister c.base 37 m37 .x6 (c.a.column)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x6 (c.a.column) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have frame : Same c p s m38 := h.frame.store e ok34 (word (retained c.a.q).length)
  have mem : view p m38 = (view p t).write64 (c.a.topic+296) (word (retained c.a.q).length) := store_view e _ _ _ _ _
  refine ⟨m38,(r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (.done _))))))))))),⟨⟨⟨l38.stable,frame,by rw [mem];exact h.saved.edit e w _⟩,l38.pc,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,by rw [mem]; exact data⟩⟩
  all_goals simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id,Nat.sub_zero]
  all_goals simp [Args.flags,Candidates.entry,word]

end Libp2p.FanoutMaintain.RISCV64
