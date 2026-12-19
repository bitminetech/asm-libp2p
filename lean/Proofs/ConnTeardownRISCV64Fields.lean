import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Scratch
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem column (e : Boundary c p s)
    (h : At c p s t (c.base+596))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (val145 : (view p t).read64 (c.frame+64) = c.a.q.peer)
    (val148 : (view p t).read64 (c.a.state+1360) = y) :
    ∃ u, Segment c.base c.caller t (columnEvents c) u ∧ At c p s u (c.base+616) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some ((((x * c.a.q.peer) <<< 6) + y)) := by
  let m149 := t
  have l149 : Live c p s m149 149 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p149_2 : m149.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok149 : c.access (c.frame+64) 8 := ⟨rfl,(.inl ⟨64,by decide,by decide,by decide,rfl⟩)⟩
  have value149 : loadWord p m149 (c.frame+64) = c.a.q.peer := by
    rw [readView]
    simp only [m149,kept_view,store_view e]
    exact val145
  let m150 := advanceRegister c.base 149 m149 .x14 (c.a.q.peer)
  obtain ⟨h149,l150⟩ := l149.load (j:=150) (ptr:=c.frame) (a:=c.frame+64) (word:=c.a.q.peer) e
    (.Regidx 2) (.Regidx 14) 64 .x14 id rfl ok149 (e.readAligned _ _ ok149) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p149_2)) value149 put14 rfl (by decide) rfl
  have r149 : Recorded c (event c.base 149 (some (c.frame+64,8))) m149 m150 := by
    apply h149.recorded
    change event c.base 149 ((m149.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p149_2]; rfl
  have p150_13 : m150.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p150_14 : m150.regs.get? .x14 = some (c.a.q.peer) := by
    simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex150 := ShellSize.RISCV64.execute_multiply (prepared c.base 150 m150) (.Regidx 13) (.Regidx 14) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans p150_13)) (reg14 _ _ ((prepare_read (by decide)).trans p150_14)) (put13 _ _)
  let m151 := advanceRegister c.base 150 m150 .x13 ((x * c.a.q.peer))
  obtain ⟨h150,l151⟩ := l150.writeReg (j:=151) e .x13 ((x * c.a.q.peer)) rfl (by decide) rfl ex150
  have r150 : Recorded c (event c.base 150) m150 m151 := h150.recorded rfl
  have p151_13 : m151.regs.get? .x13 = some ((x * c.a.q.peer)) := by
    simp (disch := decide) only [m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex151 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 151 m151) _ (.Regidx 13) (.Regidx 13) .SLLI ((x * c.a.q.peer)) 6
    (reg13 _ _ ((prepare_read (by decide)).trans p151_13)) (put13 _ _)
  let m152 := advanceRegister c.base 151 m151 .x13 (((x * c.a.q.peer) <<< 6))
  obtain ⟨h151,l152⟩ := l151.writeReg (j:=152) e .x13 (((x * c.a.q.peer) <<< 6)) rfl (by decide) rfl ex151
  have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
  have p152_10 : m152.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok152 : c.access (c.a.state+1360) 8 := ⟨rfl,(.inr (.config 1360 (by decide) (by decide)))⟩
  have value152 : loadWord p m152 (c.a.state+1360) = y := by
    rw [readView]
    simp only [m152,m151,m150,m149,kept_view,store_view e]
    exact val148
  let m153 := advanceRegister c.base 152 m152 .x14 (y)
  obtain ⟨h152,l153⟩ := l152.load (j:=153) (ptr:=c.a.state) (a:=c.a.state+1360) (word:=y) e
    (.Regidx 10) (.Regidx 14) 1360 .x14 id rfl ok152 (e.readAligned _ _ ok152) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p152_10)) value152 put14 rfl (by decide) rfl
  have r152 : Recorded c (event c.base 152 (some (c.a.state+1360,8))) m152 m153 := by
    apply h152.recorded
    change event c.base 152 ((m152.regs.get? .x10).map fun a => (a+1360#64,8)) = _
    rw [p152_10]; rfl
  have p153_13 : m153.regs.get? .x13 = some (((x * c.a.q.peer) <<< 6)) := by
    simp (disch := decide) only [m153,m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p153_14 : m153.regs.get? .x14 = some (y) := by
    simp (disch := decide) only [m153,m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex153 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 153 m153) _ (.Regidx 13) (.Regidx 14) (.Regidx 13) .ADD (((x * c.a.q.peer) <<< 6)) (y)
    (reg13 _ _ ((prepare_read (by decide)).trans p153_13)) (reg14 _ _ ((prepare_read (by decide)).trans p153_14)) (put13 _ _)
  let m154 := advanceRegister c.base 153 m153 .x13 ((((x * c.a.q.peer) <<< 6) + y))
  obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x13 ((((x * c.a.q.peer) <<< 6) + y)) rfl (by decide) rfl ex153
  have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
  have fr150 : Same c p s m150 := Same.advance h.frame c.base 149 .x14 (c.a.q.peer)
  have fr151 : Same c p s m151 := Same.advance fr150 c.base 150 .x13 ((x * c.a.q.peer))
  have fr152 : Same c p s m152 := Same.advance fr151 c.base 151 .x13 (((x * c.a.q.peer) <<< 6))
  have fr153 : Same c p s m153 := Same.advance fr152 c.base 152 .x14 (y)
  have fr154 : Same c p s m154 := Same.advance fr153 c.base 153 .x13 ((((x * c.a.q.peer) <<< 6) + y))
  have mem : view p m154 = (view p t) := by
    simp only [m154,m153,m152,m151,m150,m149,kept_view,store_view e]
  have saved : Slots c s (view p m154) := by
    simp only [mem]
    exact h.saved
  refine ⟨m154,(r149 (r150 (r151 (r152 (r153 (.done _)))))),⟨⟨l154.stable,fr154,saved⟩,l154.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m154,m153,m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]

theorem downFields (e : Boundary c p s)
    (h : At c p s t (c.base+616))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (val151 : (view p t).read64 (c.a.state+1344) = y) :
    ∃ u, Segment c.base c.caller t (downFieldsEvents c) u ∧ At c p s u (c.base+628) ∧
      (view p u) = (((view p t).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) ∧
      u.regs.get? .x10 = some (c.a.state) := by
  let m154 := t
  have l154 : Live c p s m154 154 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p154_2 : m154.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p154_13 : m154.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok154 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m155 := storeAdvanced p c.base 154 m154 (c.frame+88) (x)
  obtain ⟨h154,l155⟩ := l154.store (j:=155) (ptr:=c.frame) (a:=c.frame+88) (word:=x) e
    (.Regidx 13) (.Regidx 2) 88 rfl ok154 (e.writeAligned _ ok154) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p154_2)) (reg13 _ _ ((prepare_read (by decide)).trans p154_13)) rfl
  have r154 : Recorded c (event c.base 154 (some (c.frame+88,8))) m154 m155 := by
    apply h154.recorded
    change event c.base 154 ((m154.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p154_2]; rfl
  have p155_10 : m155.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok155 : c.access (c.a.state+1344) 8 := ⟨rfl,(.inr (.config 1344 (by decide) (by decide)))⟩
  have value155 : loadWord p m155 (c.a.state+1344) = y := by
    rw [readView]
    simp only [m155,m154,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.state+1344) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.config 1344 (by decide) (by decide)) hy)))]
    exact val151
  let m156 := advanceRegister c.base 155 m155 .x14 (y)
  obtain ⟨h155,l156⟩ := l155.load (j:=156) (ptr:=c.a.state) (a:=c.a.state+1344) (word:=y) e
    (.Regidx 10) (.Regidx 14) 1344 .x14 id rfl ok155 (e.readAligned _ _ ok155) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p155_10)) value155 put14 rfl (by decide) rfl
  have r155 : Recorded c (event c.base 155 (some (c.a.state+1344,8))) m155 m156 := by
    apply h155.recorded
    change event c.base 155 ((m155.regs.get? .x10).map fun a => (a+1344#64,8)) = _
    rw [p155_10]; rfl
  have p156_2 : m156.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m156,m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p156_14 : m156.regs.get? .x14 = some (y) := by
    simp (disch := decide) only [m156,m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok156 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m157 := storeAdvanced p c.base 156 m156 (c.frame+96) (y)
  obtain ⟨h156,l157⟩ := l156.store (j:=157) (ptr:=c.frame) (a:=c.frame+96) (word:=y) e
    (.Regidx 14) (.Regidx 2) 96 rfl ok156 (e.writeAligned _ ok156) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p156_2)) (reg14 _ _ ((prepare_read (by decide)).trans p156_14)) rfl
  have r156 : Recorded c (event c.base 156 (some (c.frame+96,8))) m156 m157 := by
    apply h156.recorded
    change event c.base 156 ((m156.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p156_2]; rfl
  have fr155 : Same c p s m155 := store_frame e h.frame ok154
  have fr156 : Same c p s m156 := Same.advance fr155 c.base 155 .x14 (y)
  have fr157 : Same c p s m157 := store_frame e fr156 ok156
  have mem : view p m157 = (((view p t).write64 (c.frame+88) (x)).write64 (c.frame+96) (y)) := by
    simp only [m157,m156,m155,m154,kept_view,store_view e]
  have saved : Slots c s (view p m157) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (x)) 96 (by decide) (by decide) (by decide) (y))
  refine ⟨m157,(r154 (r155 (r156 (.done _)))),⟨⟨l157.stable,fr157,saved⟩,l157.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m157,m156,m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]

theorem peerField (e : Boundary c p s)
    (h : At c p s t (c.base+628))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (val153 : (view p t).read64 (c.frame+56) = c.a.peer) :
    ∃ u, Segment c.base c.caller t (peerFieldEvents c) u ∧ At c p s u (c.base+640) ∧
      (view p u) = ((view p t).write64 (c.frame+104) ((c.a.peer - c.a.state))) ∧
      u.regs.get? .x10 = some (c.a.state) := by
  let m157 := t
  have l157 : Live c p s m157 157 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p157_2 : m157.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m157,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok157 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value157 : loadWord p m157 (c.frame+56) = c.a.peer := by
    rw [readView]
    simp only [m157,kept_view,store_view e]
    exact val153
  let m158 := advanceRegister c.base 157 m157 .x14 (c.a.peer)
  obtain ⟨h157,l158⟩ := l157.load (j:=158) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.peer) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok157 (e.readAligned _ _ ok157) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p157_2)) value157 put14 rfl (by decide) rfl
  have r157 : Recorded c (event c.base 157 (some (c.frame+56,8))) m157 m158 := by
    apply h157.recorded
    change event c.base 157 ((m157.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p157_2]; rfl
  have p158_14 : m158.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m158,m157,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p158_10 : m158.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m158,m157,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex158 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 158 m158) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .SUB (c.a.peer) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p158_14)) (reg10 _ _ ((prepare_read (by decide)).trans p158_10)) (put14 _ _)
  let m159 := advanceRegister c.base 158 m158 .x14 ((c.a.peer - c.a.state))
  obtain ⟨h158,l159⟩ := l158.writeReg (j:=159) e .x14 ((c.a.peer - c.a.state)) rfl (by decide) rfl ex158
  have r158 : Recorded c (event c.base 158) m158 m159 := h158.recorded rfl
  have p159_2 : m159.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m159,m158,m157,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p159_14 : m159.regs.get? .x14 = some ((c.a.peer - c.a.state)) := by
    simp (disch := decide) only [m159,m158,m157,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok159 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m160 := storeAdvanced p c.base 159 m159 (c.frame+104) ((c.a.peer - c.a.state))
  obtain ⟨h159,l160⟩ := l159.store (j:=160) (ptr:=c.frame) (a:=c.frame+104) (word:=(c.a.peer - c.a.state)) e
    (.Regidx 14) (.Regidx 2) 104 rfl ok159 (e.writeAligned _ ok159) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p159_2)) (reg14 _ _ ((prepare_read (by decide)).trans p159_14)) rfl
  have r159 : Recorded c (event c.base 159 (some (c.frame+104,8))) m159 m160 := by
    apply h159.recorded
    change event c.base 159 ((m159.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p159_2]; rfl
  have fr158 : Same c p s m158 := Same.advance h.frame c.base 157 .x14 (c.a.peer)
  have fr159 : Same c p s m159 := Same.advance fr158 c.base 158 .x14 ((c.a.peer - c.a.state))
  have fr160 : Same c p s m160 := store_frame e fr159 ok159
  have mem : view p m160 = ((view p t).write64 (c.frame+104) ((c.a.peer - c.a.state))) := by
    simp only [m160,m159,m158,m157,kept_view,store_view e]
  have saved : Slots c s (view p m160) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((c.a.peer - c.a.state)))
  refine ⟨m160,(r157 (r158 (r159 (.done _)))),⟨⟨l160.stable,fr160,saved⟩,l160.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m160,m159,m158,m157,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]

theorem actionCursor (e : Boundary c p s)
    (h : At c p s t (c.base+724))
    (val180 : (view p t).read64 (c.a.actions+8) = word c.a.q.offset)
    (val181 : (view p t).read64 (c.a.actions+16) = word (c.a.q.used+32)) :
    ∃ u, Segment c.base c.caller t (actionCursorEvents c) u ∧ At c p s u (c.base+740) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = some ((c.a.actions + word c.a.q.offset)) ∧
      u.regs.get? .x16 = some (word (c.a.q.used+32)) := by
  let m181 := t
  have l181 : Live c p s m181 181 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p181_2 : m181.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok181 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value181 : loadWord p m181 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m181,kept_view,store_view e]
    exact h.saved.actions
  let m182 := advanceRegister c.base 181 m181 .x13 (c.a.actions)
  obtain ⟨h181,l182⟩ := l181.load (j:=182) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok181 (e.readAligned _ _ ok181) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p181_2)) value181 put13 rfl (by decide) rfl
  have r181 : Recorded c (event c.base 181 (some (c.frame+24,8))) m181 m182 := by
    apply h181.recorded
    change event c.base 181 ((m181.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p181_2]; rfl
  have p182_13 : m182.regs.get? .x13 = some (c.a.actions) := by
    simp (disch := decide) only [m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok182 : c.access (c.a.actions+8) 8 := ⟨rfl,(.inr (.start))⟩
  have value182 : loadWord p m182 (c.a.actions+8) = word c.a.q.offset := by
    rw [readView]
    simp only [m182,m181,kept_view,store_view e]
    exact val180
  let m183 := advanceRegister c.base 182 m182 .x15 (word c.a.q.offset)
  obtain ⟨h182,l183⟩ := l182.load (j:=183) (ptr:=c.a.actions) (a:=c.a.actions+8) (word:=word c.a.q.offset) e
    (.Regidx 13) (.Regidx 15) 8 .x15 id rfl ok182 (e.readAligned _ _ ok182) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p182_13)) value182 put15 rfl (by decide) rfl
  have r182 : Recorded c (event c.base 182 (some (c.a.actions+8,8))) m182 m183 := by
    apply h182.recorded
    change event c.base 182 ((m182.regs.get? .x13).map fun a => (a+8#64,8)) = _
    rw [p182_13]; rfl
  have p183_13 : m183.regs.get? .x13 = some (c.a.actions) := by
    simp (disch := decide) only [m183,m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok183 : c.access (c.a.actions+16) 8 := ⟨rfl,(.inr (.used))⟩
  have value183 : loadWord p m183 (c.a.actions+16) = word (c.a.q.used+32) := by
    rw [readView]
    simp only [m183,m182,m181,kept_view,store_view e]
    exact val181
  let m184 := advanceRegister c.base 183 m183 .x16 (word (c.a.q.used+32))
  obtain ⟨h183,l184⟩ := l183.load (j:=184) (ptr:=c.a.actions) (a:=c.a.actions+16) (word:=word (c.a.q.used+32)) e
    (.Regidx 13) (.Regidx 16) 16 .x16 id rfl ok183 (e.readAligned _ _ ok183) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p183_13)) value183 put16 rfl (by decide) rfl
  have r183 : Recorded c (event c.base 183 (some (c.a.actions+16,8))) m183 m184 := by
    apply h183.recorded
    change event c.base 183 ((m183.regs.get? .x13).map fun a => (a+16#64,8)) = _
    rw [p183_13]; rfl
  have p184_13 : m184.regs.get? .x13 = some (c.a.actions) := by
    simp (disch := decide) only [m184,m183,m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p184_15 : m184.regs.get? .x15 = some (word c.a.q.offset) := by
    simp (disch := decide) only [m184,m183,m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex184 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 184 m184) _ (.Regidx 13) (.Regidx 15) (.Regidx 13) .ADD (c.a.actions) (word c.a.q.offset)
    (reg13 _ _ ((prepare_read (by decide)).trans p184_13)) (reg15 _ _ ((prepare_read (by decide)).trans p184_15)) (put13 _ _)
  let m185 := advanceRegister c.base 184 m184 .x13 ((c.a.actions + word c.a.q.offset))
  obtain ⟨h184,l185⟩ := l184.writeReg (j:=185) e .x13 ((c.a.actions + word c.a.q.offset)) rfl (by decide) rfl ex184
  have r184 : Recorded c (event c.base 184) m184 m185 := h184.recorded rfl
  have fr182 : Same c p s m182 := Same.advance h.frame c.base 181 .x13 (c.a.actions)
  have fr183 : Same c p s m183 := Same.advance fr182 c.base 182 .x15 (word c.a.q.offset)
  have fr184 : Same c p s m184 := Same.advance fr183 c.base 183 .x16 (word (c.a.q.used+32))
  have fr185 : Same c p s m185 := Same.advance fr184 c.base 184 .x13 ((c.a.actions + word c.a.q.offset))
  have mem : view p m185 = (view p t) := by
    simp only [m185,m184,m183,m182,m181,kept_view,store_view e]
  have saved : Slots c s (view p m185) := by
    simp only [mem]
    exact h.saved
  refine ⟨m185,(r181 (r182 (r183 (r184 (.done _))))),⟨⟨l185.stable,fr185,saved⟩,l185.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m185,m184,m183,m182,m181,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

theorem actionBody (e : Boundary c p s)
    (h : At c p s t (c.base+740))
    (in3 : t.regs.get? .x13 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) :
    ∃ u, Segment c.base c.caller t (actionBodyEvents c) u ∧ At c p s u (c.base+748) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = some (((x + y) - 32)) := by
  let m185 := t
  have l185 : Live c p s m185 185 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p185_13 : m185.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in6]
  have p185_16 : m185.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in6]
  have ex185 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 185 m185) _ (.Regidx 13) (.Regidx 16) (.Regidx 13) .ADD (x) (y)
    (reg13 _ _ ((prepare_read (by decide)).trans p185_13)) (reg16 _ _ ((prepare_read (by decide)).trans p185_16)) (put13 _ _)
  let m186 := advanceRegister c.base 185 m185 .x13 ((x + y))
  obtain ⟨h185,l186⟩ := l185.writeReg (j:=186) e .x13 ((x + y)) rfl (by decide) rfl ex185
  have r185 : Recorded c (event c.base 185) m185 m186 := h185.recorded rfl
  have p186_13 : m186.regs.get? .x13 = some ((x + y)) := by
    simp (disch := decide) only [m186,m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in6]
  have ex186 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 186 m186) _ (.Regidx 13) (.Regidx 13) .ADDI ((x + y)) 4064
    (reg13 _ _ ((prepare_read (by decide)).trans p186_13)) (put13 _ _)
  have subSize (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4064 = a - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subSize] at ex186
  let m187 := advanceRegister c.base 186 m186 .x13 (((x + y) - 32))
  obtain ⟨h186,l187⟩ := l186.writeReg (j:=187) e .x13 (((x + y) - 32)) rfl (by decide) rfl ex186
  have r186 : Recorded c (event c.base 186) m186 m187 := h186.recorded rfl
  have fr186 : Same c p s m186 := Same.advance h.frame c.base 185 .x13 ((x + y))
  have fr187 : Same c p s m187 := Same.advance fr186 c.base 186 .x13 (((x + y) - 32))
  have mem : view p m187 = (view p t) := by
    simp only [m187,m186,m185,kept_view,store_view e]
  have saved : Slots c s (view p m187) := by
    simp only [mem]
    exact h.saved
  refine ⟨m187,(r185 (r186 (.done _))),⟨⟨l187.stable,fr187,saved⟩,l187.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m187,m186,m185,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3,in6]


end Libp2p.ConnTeardown.RISCV64
