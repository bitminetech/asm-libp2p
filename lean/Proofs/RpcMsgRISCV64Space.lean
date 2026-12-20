import Models.RpcMsgRISCV64ExtraEvents
import Proofs.RpcMsgRISCV64Scratch
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem saveSlot (e : Boundary c p s)
    (h : At c p s t (c.base+600))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in7 : t.regs.get? .x17 = some (v)) :
    ∃ u, Segment c.base c.caller t (saveSlotEvents c) u ∧ At c p s u (c.base+620) ∧
      (view p u) = (((view p t).write64 (c.frame+96) (y)).write64 (c.frame+104) ((((v + 1) <<< 32) ||| x))) := by
  let m150 := t
  have l150 : Live c p s m150 150 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p150_2 : m150.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have p150_15 : m150.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have ok150 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m151 := storeAdvanced p c.base 150 m150 (c.frame+96) (y)
  obtain ⟨h150,l151⟩ := l150.store (j:=151) (ptr:=c.frame) (a:=c.frame+96) (word:=y) e
    (.Regidx 15) (.Regidx 2) 96 rfl ok150 (e.writeAligned _ ok150) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p150_2)) (reg15 _ _ ((prepare_read (by decide)).trans p150_15)) rfl
  have r150 : Recorded c (event c.base 150 (some (c.frame+96,8))) m150 m151 := by
    apply h150.recorded
    change event c.base 150 ((m150.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p150_2]; rfl
  have p151_17 : m151.regs.get? .x17 = some (v) := by
    simp (disch := decide) only [m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have ex151 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 151 m151) _ (.Regidx 17) (.Regidx 17) .ADDI (v) 1
    (reg17 _ _ ((prepare_read (by decide)).trans p151_17)) (put17 _ _)
  let m152 := advanceRegister c.base 151 m151 .x17 ((v + 1))
  obtain ⟨h151,l152⟩ := l151.writeReg (j:=152) e .x17 ((v + 1)) rfl (by decide) rfl ex151
  have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
  have p152_17 : m152.regs.get? .x17 = some ((v + 1)) := by
    simp (disch := decide) only [m152,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have ex152 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 152 m152) _ (.Regidx 17) (.Regidx 17) .SLLI ((v + 1)) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p152_17)) (put17 _ _)
  let m153 := advanceRegister c.base 152 m152 .x17 (((v + 1) <<< 32))
  obtain ⟨h152,l153⟩ := l152.writeReg (j:=153) e .x17 (((v + 1) <<< 32)) rfl (by decide) rfl ex152
  have r152 : Recorded c (event c.base 152) m152 m153 := h152.recorded rfl
  have p153_17 : m153.regs.get? .x17 = some (((v + 1) <<< 32)) := by
    simp (disch := decide) only [m153,m152,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have p153_14 : m153.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m153,m152,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have ex153 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 153 m153) _ (.Regidx 17) (.Regidx 14) (.Regidx 17) .OR (((v + 1) <<< 32)) (x)
    (reg17 _ _ ((prepare_read (by decide)).trans p153_17)) (reg14 _ _ ((prepare_read (by decide)).trans p153_14)) (put17 _ _)
  let m154 := advanceRegister c.base 153 m153 .x17 ((((v + 1) <<< 32) ||| x))
  obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x17 ((((v + 1) <<< 32) ||| x)) rfl (by decide) rfl ex153
  have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
  have p154_2 : m154.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m154,m153,m152,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have p154_17 : m154.regs.get? .x17 = some ((((v + 1) <<< 32) ||| x)) := by
    simp (disch := decide) only [m154,m153,m152,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]
  have ok154 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m155 := storeAdvanced p c.base 154 m154 (c.frame+104) ((((v + 1) <<< 32) ||| x))
  obtain ⟨h154,l155⟩ := l154.store (j:=155) (ptr:=c.frame) (a:=c.frame+104) (word:=(((v + 1) <<< 32) ||| x)) e
    (.Regidx 17) (.Regidx 2) 104 rfl ok154 (e.writeAligned _ ok154) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p154_2)) (reg17 _ _ ((prepare_read (by decide)).trans p154_17)) rfl
  have r154 : Recorded c (event c.base 154 (some (c.frame+104,8))) m154 m155 := by
    apply h154.recorded
    change event c.base 154 ((m154.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p154_2]; rfl
  have fr151 : Same c p s m151 := store_frame e h.frame ok150
  have fr152 : Same c p s m152 := Same.advance fr151 c.base 151 .x17 ((v + 1))
  have fr153 : Same c p s m153 := Same.advance fr152 c.base 152 .x17 (((v + 1) <<< 32))
  have fr154 : Same c p s m154 := Same.advance fr153 c.base 153 .x17 ((((v + 1) <<< 32) ||| x))
  have fr155 : Same c p s m155 := store_frame e fr154 ok154
  have mem : view p m155 = (((view p t).write64 (c.frame+96) (y)).write64 (c.frame+104) ((((v + 1) <<< 32) ||| x))) := by
    simp only [m155,m154,m153,m152,m151,m150,kept_view,store_view e]
  have saved : Slots c s (view p m155) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (y)) 104 (by decide) (by decide) (by decide) ((((v + 1) <<< 32) ||| x)))
  refine ⟨m155,(r150 (r151 (r152 (r153 (r154 (.done _)))))),⟨⟨l155.stable,fr155,saved⟩,l155.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m155,m154,m153,m152,m151,m150,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in7]


theorem readSpace (e : Boundary c p s)
    (h : At c p s t (c.base+620))
    (fit156 : c.a.readWord (c.a.actions))
    (val142 : (view p t).read64 (c.a.actions) = word c.a.q.capacity)
    (fit157 : c.a.readWord (c.a.actions+8))
    (val143 : (view p t).read64 (c.a.actions+8) = word c.a.q.first)
    (fit158 : c.a.readWord (c.a.actions+16))
    (val144 : (view p t).read64 (c.a.actions+16) = word c.a.q.count) :
    ∃ u, Segment c.base c.caller t (readSpaceEvents c) u ∧ At c p s u (c.base+644) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = some (c.a.actions) ∧
      u.regs.get? .x14 = some ((word c.a.q.capacity - (word c.a.q.first + word c.a.q.count))) ∧
      u.regs.get? .x15 = some ((word c.a.q.first + word c.a.q.count)) ∧
      u.regs.get? .x16 = some (word c.a.q.count) := by
  let m155 := t
  have l155 : Live c p s m155 155 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p155_2 : m155.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok155 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value155 : loadWord p m155 (c.frame+32) = c.a.actions := by
    rw [readView]
    simp only [m155,kept_view,store_view e]
    exact h.saved.actions
  let m156 := advanceRegister c.base 155 m155 .x11 (c.a.actions)
  obtain ⟨h155,l156⟩ := l155.load (j:=156) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 11) 32 .x11 id rfl ok155 (e.readAligned _ _ ok155) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p155_2)) value155 put11 rfl (by decide) rfl
  have r155 : Recorded c (event c.base 155 (some (c.frame+32,8))) m155 m156 := by
    apply h155.recorded
    change event c.base 155 ((m155.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p155_2]; rfl
  have p156_11 : m156.regs.get? .x11 = some (c.a.actions) := by
    simp (disch := decide) only [m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok156 : c.access (c.a.actions) 8 := ⟨rfl,(.inr fit156)⟩
  have value156 : loadWord p m156 (c.a.actions) = word c.a.q.capacity := by
    rw [readView]
    simp only [m156,m155,kept_view,store_view e]
    exact val142
  let m157 := advanceRegister c.base 156 m156 .x14 (word c.a.q.capacity)
  obtain ⟨h156,l157⟩ := l156.load (j:=157) (ptr:=c.a.actions) (a:=c.a.actions) (word:=word c.a.q.capacity) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok156 (e.readAligned _ _ ok156) (by change c.a.actions + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p156_11)) value156 put14 rfl (by decide) rfl
  have r156 : Recorded c (event c.base 156 (some (c.a.actions,8))) m156 m157 := by
    apply h156.recorded
    change event c.base 156 ((m156.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p156_11]; simp
  have p157_11 : m157.regs.get? .x11 = some (c.a.actions) := by
    simp (disch := decide) only [m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok157 : c.access (c.a.actions+8) 8 := ⟨rfl,(.inr fit157)⟩
  have value157 : loadWord p m157 (c.a.actions+8) = word c.a.q.first := by
    rw [readView]
    simp only [m157,m156,m155,kept_view,store_view e]
    exact val143
  let m158 := advanceRegister c.base 157 m157 .x15 (word c.a.q.first)
  obtain ⟨h157,l158⟩ := l157.load (j:=158) (ptr:=c.a.actions) (a:=c.a.actions+8) (word:=word c.a.q.first) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok157 (e.readAligned _ _ ok157) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p157_11)) value157 put15 rfl (by decide) rfl
  have r157 : Recorded c (event c.base 157 (some (c.a.actions+8,8))) m157 m158 := by
    apply h157.recorded
    change event c.base 157 ((m157.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p157_11]; rfl
  have p158_11 : m158.regs.get? .x11 = some (c.a.actions) := by
    simp (disch := decide) only [m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok158 : c.access (c.a.actions+16) 8 := ⟨rfl,(.inr fit158)⟩
  have value158 : loadWord p m158 (c.a.actions+16) = word c.a.q.count := by
    rw [readView]
    simp only [m158,m157,m156,m155,kept_view,store_view e]
    exact val144
  let m159 := advanceRegister c.base 158 m158 .x16 (word c.a.q.count)
  obtain ⟨h158,l159⟩ := l158.load (j:=159) (ptr:=c.a.actions) (a:=c.a.actions+16) (word:=word c.a.q.count) e
    (.Regidx 11) (.Regidx 16) 16 .x16 id rfl ok158 (e.readAligned _ _ ok158) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p158_11)) value158 put16 rfl (by decide) rfl
  have r158 : Recorded c (event c.base 158 (some (c.a.actions+16,8))) m158 m159 := by
    apply h158.recorded
    change event c.base 158 ((m158.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p158_11]; rfl
  have p159_15 : m159.regs.get? .x15 = some (word c.a.q.first) := by
    simp (disch := decide) only [m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p159_16 : m159.regs.get? .x16 = some (word c.a.q.count) := by
    simp (disch := decide) only [m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex159 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 159 m159) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .ADD (word c.a.q.first) (word c.a.q.count)
    (reg15 _ _ ((prepare_read (by decide)).trans p159_15)) (reg16 _ _ ((prepare_read (by decide)).trans p159_16)) (put15 _ _)
  let m160 := advanceRegister c.base 159 m159 .x15 ((word c.a.q.first + word c.a.q.count))
  obtain ⟨h159,l160⟩ := l159.writeReg (j:=160) e .x15 ((word c.a.q.first + word c.a.q.count)) rfl (by decide) rfl ex159
  have r159 : Recorded c (event c.base 159) m159 m160 := h159.recorded rfl
  have p160_14 : m160.regs.get? .x14 = some (word c.a.q.capacity) := by
    simp (disch := decide) only [m160,m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p160_15 : m160.regs.get? .x15 = some ((word c.a.q.first + word c.a.q.count)) := by
    simp (disch := decide) only [m160,m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex160 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 160 m160) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .SUB (word c.a.q.capacity) ((word c.a.q.first + word c.a.q.count))
    (reg14 _ _ ((prepare_read (by decide)).trans p160_14)) (reg15 _ _ ((prepare_read (by decide)).trans p160_15)) (put14 _ _)
  let m161 := advanceRegister c.base 160 m160 .x14 ((word c.a.q.capacity - (word c.a.q.first + word c.a.q.count)))
  obtain ⟨h160,l161⟩ := l160.writeReg (j:=161) e .x14 ((word c.a.q.capacity - (word c.a.q.first + word c.a.q.count))) rfl (by decide) rfl ex160
  have r160 : Recorded c (event c.base 160) m160 m161 := h160.recorded rfl
  have fr156 : Same c p s m156 := Same.advance h.frame c.base 155 .x11 (c.a.actions)
  have fr157 : Same c p s m157 := Same.advance fr156 c.base 156 .x14 (word c.a.q.capacity)
  have fr158 : Same c p s m158 := Same.advance fr157 c.base 157 .x15 (word c.a.q.first)
  have fr159 : Same c p s m159 := Same.advance fr158 c.base 158 .x16 (word c.a.q.count)
  have fr160 : Same c p s m160 := Same.advance fr159 c.base 159 .x15 ((word c.a.q.first + word c.a.q.count))
  have fr161 : Same c p s m161 := Same.advance fr160 c.base 160 .x14 ((word c.a.q.capacity - (word c.a.q.first + word c.a.q.count)))
  have mem : view p m161 = (view p t) := by
    simp only [m161,m160,m159,m158,m157,m156,m155,kept_view,store_view e]
  have saved : Slots c s (view p m161) := by
    simp only [mem]
    exact h.saved
  refine ⟨m161,(r155 (r156 (r157 (r158 (r159 (r160 (.done _))))))),⟨⟨l161.stable,fr161,saved⟩,l161.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m161,m160,m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem required (e : Boundary c p s) (len : Word)
    (h : At c p s t (c.base+644))
    (in1 : t.regs.get? .x11 = some (c.a.actions))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (in6 : t.regs.get? .x16 = some (v))
    (val147 : (view p t).read64 (c.frame+128) = len) :
    ∃ u, Segment c.base c.caller t (requiredEvents c) u ∧ At c p s u (c.base+660) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = some (c.a.actions) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some (y) ∧
      u.regs.get? .x16 = some (v) ∧
      u.regs.get? .x17 = some (((len + 63) &&& (-8))) ∧
      u.regs.get? .x10 = some ((1#64)) := by
  let m161 := t
  have l161 : Live c p s m161 161 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p161_2 : m161.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5,in6]
  have ok161 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value161 : loadWord p m161 (c.frame+128) = len := by
    rw [readView]
    simp only [m161,kept_view,store_view e]
    exact val147
  let m162 := advanceRegister c.base 161 m161 .x17 (len)
  obtain ⟨h161,l162⟩ := l161.load (j:=162) (ptr:=c.frame) (a:=c.frame+128) (word:=len) e
    (.Regidx 2) (.Regidx 17) 128 .x17 id rfl ok161 (e.readAligned _ _ ok161) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p161_2)) value161 put17 rfl (by decide) rfl
  have r161 : Recorded c (event c.base 161 (some (c.frame+128,8))) m161 m162 := by
    apply h161.recorded
    change event c.base 161 ((m161.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p161_2]; rfl
  have p162_17 : m162.regs.get? .x17 = some (len) := by
    simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5,in6]
  have ex162 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 162 m162) _ (.Regidx 17) (.Regidx 17) .ADDI (len) 63
    (reg17 _ _ ((prepare_read (by decide)).trans p162_17)) (put17 _ _)
  let m163 := advanceRegister c.base 162 m162 .x17 ((len + 63))
  obtain ⟨h162,l163⟩ := l162.writeReg (j:=163) e .x17 ((len + 63)) rfl (by decide) rfl ex162
  have r162 : Recorded c (event c.base 162) m162 m163 := h162.recorded rfl
  have p163_17 : m163.regs.get? .x17 = some ((len + 63)) := by
    simp (disch := decide) only [m163,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5,in6]
  have ex163 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 163 m163) _ (.Regidx 17) (.Regidx 17) .ANDI ((len + 63)) 4088
    (reg17 _ _ ((prepare_read (by decide)).trans p163_17)) (put17 _ _)
  let m164 := advanceRegister c.base 163 m163 .x17 (((len + 63) &&& (-8)))
  obtain ⟨h163,l164⟩ := l163.writeReg (j:=164) e .x17 (((len + 63) &&& (-8))) rfl (by decide) rfl ex163
  have r163 : Recorded c (event c.base 163) m163 m164 := h163.recorded rfl
  have ex164 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 164 m164) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 1
    rfl (put10 _ _)
  let m165 := advanceRegister c.base 164 m164 .x10 ((1#64))
  obtain ⟨h164,l165⟩ := l164.writeReg (j:=165) e .x10 ((1#64)) rfl (by decide) rfl ex164
  have r164 : Recorded c (event c.base 164) m164 m165 := h164.recorded rfl
  have fr162 : Same c p s m162 := Same.advance h.frame c.base 161 .x17 (len)
  have fr163 : Same c p s m163 := Same.advance fr162 c.base 162 .x17 ((len + 63))
  have fr164 : Same c p s m164 := Same.advance fr163 c.base 163 .x17 (((len + 63) &&& (-8)))
  have fr165 : Same c p s m165 := Same.advance fr164 c.base 164 .x10 ((1#64))
  have mem : view p m165 = (view p t) := by
    simp only [m165,m164,m163,m162,m161,kept_view,store_view e]
  have saved : Slots c s (view p m165) := by
    simp only [mem]
    exact h.saved
  refine ⟨m165,(r161 (r162 (r163 (r164 (.done _))))),⟨⟨l165.stable,fr165,saved⟩,l165.pc,?_⟩,mem,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m165,m164,m163,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5,in6]


end Libp2p.RpcMsg.RISCV64
