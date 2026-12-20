import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem actionArgs (e : Boundary c p s)
    (h : At c p s t (c.base+560))
    (fit141 : c.a.readWord (c.a.actions+8))
    (val139 : (view p t).read64 (c.a.actions+8) = word c.a.q.first)
    (fit142 : c.a.readWord (c.a.actions+16))
    (val140 : (view p t).read64 (c.a.actions+16) = word c.a.q.count)
    (val144 : (view p t).read64 (c.frame+128) = x) :
    ∃ u, Segment c.base c.caller t (actionArgsEvents c) u ∧ At c p s u (c.base+612) ∧
      (view p u) = ((((view p t).write64 (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))).write64 (c.frame+472) (((x + 95) &&& (-8)))).write64 (c.frame+480) ((20#64))) ∧
      u.regs.get? .x10 = some (c.a.actions) ∧
      u.regs.get? .x11 = some (c.frame+472) := by
  let m140 := t
  have l140 : Live c p s m140 140 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p140_2 : m140.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok140 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value140 : loadWord p m140 (c.frame+32) = c.a.actions := by
    rw [readView]
    simp only [m140,kept_view,store_view e]
    exact h.saved.actions
  let m141 := advanceRegister c.base 140 m140 .x10 (c.a.actions)
  obtain ⟨h140,l141⟩ := l140.load (j:=141) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok140 (e.readAligned _ _ ok140) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p140_2)) value140 put10 rfl (by decide) rfl
  have r140 : Recorded c (event c.base 140 (some (c.frame+32,8))) m140 m141 := by
    apply h140.recorded
    change event c.base 140 ((m140.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p140_2]; rfl
  have p141_10 : m141.regs.get? .x10 = some (c.a.actions) := by
    simp (disch := decide) only [m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok141 : c.access (c.a.actions+8) 8 := ⟨rfl,(.inr fit141)⟩
  have value141 : loadWord p m141 (c.a.actions+8) = word c.a.q.first := by
    rw [readView]
    simp only [m141,m140,kept_view,store_view e]
    exact val139
  let m142 := advanceRegister c.base 141 m141 .x14 (word c.a.q.first)
  obtain ⟨h141,l142⟩ := l141.load (j:=142) (ptr:=c.a.actions) (a:=c.a.actions+8) (word:=word c.a.q.first) e
    (.Regidx 10) (.Regidx 14) 8 .x14 id rfl ok141 (e.readAligned _ _ ok141) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p141_10)) value141 put14 rfl (by decide) rfl
  have r141 : Recorded c (event c.base 141 (some (c.a.actions+8,8))) m141 m142 := by
    apply h141.recorded
    change event c.base 141 ((m141.regs.get? .x10).map fun a => (a+8#64,8)) = _
    rw [p141_10]; rfl
  have p142_10 : m142.regs.get? .x10 = some (c.a.actions) := by
    simp (disch := decide) only [m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok142 : c.access (c.a.actions+16) 8 := ⟨rfl,(.inr fit142)⟩
  have value142 : loadWord p m142 (c.a.actions+16) = word c.a.q.count := by
    rw [readView]
    simp only [m142,m141,m140,kept_view,store_view e]
    exact val140
  let m143 := advanceRegister c.base 142 m142 .x15 (word c.a.q.count)
  obtain ⟨h142,l143⟩ := l142.load (j:=143) (ptr:=c.a.actions) (a:=c.a.actions+16) (word:=word c.a.q.count) e
    (.Regidx 10) (.Regidx 15) 16 .x15 id rfl ok142 (e.readAligned _ _ ok142) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p142_10)) value142 put15 rfl (by decide) rfl
  have r142 : Recorded c (event c.base 142 (some (c.a.actions+16,8))) m142 m143 := by
    apply h142.recorded
    change event c.base 142 ((m142.regs.get? .x10).map fun a => (a+16#64,8)) = _
    rw [p142_10]; rfl
  have p143_14 : m143.regs.get? .x14 = some (word c.a.q.first) := by
    simp (disch := decide) only [m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p143_15 : m143.regs.get? .x15 = some (word c.a.q.count) := by
    simp (disch := decide) only [m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex143 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 143 m143) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .ADD (word c.a.q.first) (word c.a.q.count)
    (reg14 _ _ ((prepare_read (by decide)).trans p143_14)) (reg15 _ _ ((prepare_read (by decide)).trans p143_15)) (put14 _ _)
  let m144 := advanceRegister c.base 143 m143 .x14 ((word c.a.q.first + word c.a.q.count))
  obtain ⟨h143,l144⟩ := l143.writeReg (j:=144) e .x14 ((word c.a.q.first + word c.a.q.count)) rfl (by decide) rfl ex143
  have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
  have p144_14 : m144.regs.get? .x14 = some ((word c.a.q.first + word c.a.q.count)) := by
    simp (disch := decide) only [m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p144_10 : m144.regs.get? .x10 = some (c.a.actions) := by
    simp (disch := decide) only [m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex144 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 144 m144) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD ((word c.a.q.first + word c.a.q.count)) (c.a.actions)
    (reg14 _ _ ((prepare_read (by decide)).trans p144_14)) (reg10 _ _ ((prepare_read (by decide)).trans p144_10)) (put14 _ _)
  let m145 := advanceRegister c.base 144 m144 .x14 (((word c.a.q.first + word c.a.q.count) + c.a.actions))
  obtain ⟨h144,l145⟩ := l144.writeReg (j:=145) e .x14 (((word c.a.q.first + word c.a.q.count) + c.a.actions)) rfl (by decide) rfl ex144
  have r144 : Recorded c (event c.base 144) m144 m145 := h144.recorded rfl
  have p145_2 : m145.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p145_14 : m145.regs.get? .x14 = some (((word c.a.q.first + word c.a.q.count) + c.a.actions)) := by
    simp (disch := decide) only [m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok145 : c.writable (c.frame+488) := (.inl ⟨488,by decide,by decide,by decide,rfl⟩)
  let m146 := storeAdvanced p c.base 145 m145 (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))
  obtain ⟨h145,l146⟩ := l145.store (j:=146) (ptr:=c.frame) (a:=c.frame+488) (word:=((word c.a.q.first + word c.a.q.count) + c.a.actions)) e
    (.Regidx 14) (.Regidx 2) 488 rfl ok145 (e.writeAligned _ ok145) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p145_2)) (reg14 _ _ ((prepare_read (by decide)).trans p145_14)) rfl
  have r145 : Recorded c (event c.base 145 (some (c.frame+488,8))) m145 m146 := by
    apply h145.recorded
    change event c.base 145 ((m145.regs.get? .x2).map fun a => (a+488#64,8)) = _
    rw [p145_2]; rfl
  have p146_2 : m146.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok146 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value146 : loadWord p m146 (c.frame+128) = x := by
    rw [readView]
    simp only [m146,m145,m144,m143,m142,m141,m140,kept_view,store_view e]
    rw [savedWord e _ (c.frame+488) (c.frame+128) _ ⟨488,by decide,by decide,by decide,rfl⟩ ⟨128,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val144
  let m147 := advanceRegister c.base 146 m146 .x14 (x)
  obtain ⟨h146,l147⟩ := l146.load (j:=147) (ptr:=c.frame) (a:=c.frame+128) (word:=x) e
    (.Regidx 2) (.Regidx 14) 128 .x14 id rfl ok146 (e.readAligned _ _ ok146) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p146_2)) value146 put14 rfl (by decide) rfl
  have r146 : Recorded c (event c.base 146 (some (c.frame+128,8))) m146 m147 := by
    apply h146.recorded
    change event c.base 146 ((m146.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p146_2]; rfl
  have p147_14 : m147.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex147 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 147 m147) _ (.Regidx 14) (.Regidx 14) .ADDI (x) 95
    (reg14 _ _ ((prepare_read (by decide)).trans p147_14)) (put14 _ _)
  let m148 := advanceRegister c.base 147 m147 .x14 ((x + 95))
  obtain ⟨h147,l148⟩ := l147.writeReg (j:=148) e .x14 ((x + 95)) rfl (by decide) rfl ex147
  have r147 : Recorded c (event c.base 147) m147 m148 := h147.recorded rfl
  have p148_14 : m148.regs.get? .x14 = some ((x + 95)) := by
    simp (disch := decide) only [m148,m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex148 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 148 m148) _ (.Regidx 14) (.Regidx 14) .ANDI ((x + 95)) 4088
    (reg14 _ _ ((prepare_read (by decide)).trans p148_14)) (put14 _ _)
  let m149 := advanceRegister c.base 148 m148 .x14 (((x + 95) &&& (-8)))
  obtain ⟨h148,l149⟩ := l148.writeReg (j:=149) e .x14 (((x + 95) &&& (-8))) rfl (by decide) rfl ex148
  have r148 : Recorded c (event c.base 148) m148 m149 := h148.recorded rfl
  have p149_2 : m149.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p149_14 : m149.regs.get? .x14 = some (((x + 95) &&& (-8))) := by
    simp (disch := decide) only [m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok149 : c.writable (c.frame+472) := (.inl ⟨472,by decide,by decide,by decide,rfl⟩)
  let m150 := storeAdvanced p c.base 149 m149 (c.frame+472) (((x + 95) &&& (-8)))
  obtain ⟨h149,l150⟩ := l149.store (j:=150) (ptr:=c.frame) (a:=c.frame+472) (word:=((x + 95) &&& (-8))) e
    (.Regidx 14) (.Regidx 2) 472 rfl ok149 (e.writeAligned _ ok149) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p149_2)) (reg14 _ _ ((prepare_read (by decide)).trans p149_14)) rfl
  have r149 : Recorded c (event c.base 149 (some (c.frame+472,8))) m149 m150 := by
    apply h149.recorded
    change event c.base 149 ((m149.regs.get? .x2).map fun a => (a+472#64,8)) = _
    rw [p149_2]; rfl
  have ex150 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 150 m150) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 20
    rfl (put16 _ _)
  let m151 := advanceRegister c.base 150 m150 .x16 ((20#64))
  obtain ⟨h150,l151⟩ := l150.writeReg (j:=151) e .x16 ((20#64)) rfl (by decide) rfl ex150
  have r150 : Recorded c (event c.base 150) m150 m151 := h150.recorded rfl
  have p151_2 : m151.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p151_16 : m151.regs.get? .x16 = some ((20#64)) := by
    simp (disch := decide) only [m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok151 : c.writable (c.frame+480) := (.inl ⟨480,by decide,by decide,by decide,rfl⟩)
  let m152 := storeAdvanced p c.base 151 m151 (c.frame+480) ((20#64))
  obtain ⟨h151,l152⟩ := l151.store (j:=152) (ptr:=c.frame) (a:=c.frame+480) (word:=(20#64)) e
    (.Regidx 16) (.Regidx 2) 480 rfl ok151 (e.writeAligned _ ok151) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p151_2)) (reg16 _ _ ((prepare_read (by decide)).trans p151_16)) rfl
  have r151 : Recorded c (event c.base 151 (some (c.frame+480,8))) m151 m152 := by
    apply h151.recorded
    change event c.base 151 ((m151.regs.get? .x2).map fun a => (a+480#64,8)) = _
    rw [p151_2]; rfl
  have p152_2 : m152.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex152 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 152 m152) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 472
    (read_x2 _ _ ((prepare_read (by decide)).trans p152_2)) (put11 _ _)
  let m153 := advanceRegister c.base 152 m152 .x11 (c.frame+472)
  obtain ⟨h152,l153⟩ := l152.writeReg (j:=153) e .x11 (c.frame+472) rfl (by decide) rfl ex152
  have r152 : Recorded c (event c.base 152) m152 m153 := h152.recorded rfl
  have fr141 : Same c p s m141 := Same.advance h.frame c.base 140 .x10 (c.a.actions)
  have fr142 : Same c p s m142 := Same.advance fr141 c.base 141 .x14 (word c.a.q.first)
  have fr143 : Same c p s m143 := Same.advance fr142 c.base 142 .x15 (word c.a.q.count)
  have fr144 : Same c p s m144 := Same.advance fr143 c.base 143 .x14 ((word c.a.q.first + word c.a.q.count))
  have fr145 : Same c p s m145 := Same.advance fr144 c.base 144 .x14 (((word c.a.q.first + word c.a.q.count) + c.a.actions))
  have fr146 : Same c p s m146 := store_frame e fr145 ok145
  have fr147 : Same c p s m147 := Same.advance fr146 c.base 146 .x14 (x)
  have fr148 : Same c p s m148 := Same.advance fr147 c.base 147 .x14 ((x + 95))
  have fr149 : Same c p s m149 := Same.advance fr148 c.base 148 .x14 (((x + 95) &&& (-8)))
  have fr150 : Same c p s m150 := store_frame e fr149 ok149
  have fr151 : Same c p s m151 := Same.advance fr150 c.base 150 .x16 ((20#64))
  have fr152 : Same c p s m152 := store_frame e fr151 ok151
  have fr153 : Same c p s m153 := Same.advance fr152 c.base 152 .x11 (c.frame+472)
  have mem : view p m153 = ((((view p t).write64 (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))).write64 (c.frame+472) (((x + 95) &&& (-8)))).write64 (c.frame+480) ((20#64))) := by
    simp only [m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,kept_view,store_view e]
  have saved : Slots c s (view p m153) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 488 (by decide) (by decide) (by decide) (((word c.a.q.first + word c.a.q.count) + c.a.actions))) 472 (by decide) (by decide) (by decide) (((x + 95) &&& (-8)))) 480 (by decide) (by decide) (by decide) ((20#64)))
  refine ⟨m153,(r140 (r141 (r142 (r143 (r144 (r145 (r146 (r147 (r148 (r149 (r150 (r151 (r152 (.done _)))))))))))))),⟨⟨l153.stable,fr153,saved⟩,l153.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,m140,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem firstWords (e : Boundary c p s)
    (h : At c p s t (c.base+620))
    (val153 : (view p t).read64 (c.frame+488) = c.a.dest)
    (val154 : (view p t).read64 (c.frame+48) = x)
    (fit157 : c.a.editWord (c.a.dest+16))
    (val156 : (view p t).read64 (c.frame+136) = y)
    (fit159 : c.a.editWord (c.a.dest+24))
    (val158 : (view p t).read64 (c.frame+128) = v)
    (fit161 : c.a.editWord (c.a.dest+32)) :
    ∃ u, Segment c.base c.caller t (firstWordsEvents c) u ∧ At c p s u (c.base+648) ∧
      (view p u) = ((((view p t).write64 (c.a.dest+16) (x)).write64 (c.a.dest+24) (y)).write64 (c.a.dest+32) (v)) ∧
      u.regs.get? .x14 = some (c.a.dest) := by
  let m155 := t
  have l155 : Live c p s m155 155 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p155_2 : m155.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok155 : c.access (c.frame+488) 8 := ⟨rfl,(.inl ⟨488,by decide,by decide,by decide,rfl⟩)⟩
  have value155 : loadWord p m155 (c.frame+488) = c.a.dest := by
    rw [readView]
    simp only [m155,kept_view,store_view e]
    exact val153
  let m156 := advanceRegister c.base 155 m155 .x14 (c.a.dest)
  obtain ⟨h155,l156⟩ := l155.load (j:=156) (ptr:=c.frame) (a:=c.frame+488) (word:=c.a.dest) e
    (.Regidx 2) (.Regidx 14) 488 .x14 id rfl ok155 (e.readAligned _ _ ok155) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p155_2)) value155 put14 rfl (by decide) rfl
  have r155 : Recorded c (event c.base 155 (some (c.frame+488,8))) m155 m156 := by
    apply h155.recorded
    change event c.base 155 ((m155.regs.get? .x2).map fun a => (a+488#64,8)) = _
    rw [p155_2]; rfl
  have p156_2 : m156.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok156 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value156 : loadWord p m156 (c.frame+48) = x := by
    rw [readView]
    simp only [m156,m155,kept_view,store_view e]
    exact val154
  let m157 := advanceRegister c.base 156 m156 .x16 (x)
  obtain ⟨h156,l157⟩ := l156.load (j:=157) (ptr:=c.frame) (a:=c.frame+48) (word:=x) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok156 (e.readAligned _ _ ok156) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p156_2)) value156 put16 rfl (by decide) rfl
  have r156 : Recorded c (event c.base 156 (some (c.frame+48,8))) m156 m157 := by
    apply h156.recorded
    change event c.base 156 ((m156.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p156_2]; rfl
  have p157_14 : m157.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p157_16 : m157.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok157 : c.writable (c.a.dest+16) := (.inr fit157)
  let m158 := storeAdvanced p c.base 157 m157 (c.a.dest+16) (x)
  obtain ⟨h157,l158⟩ := l157.store (j:=158) (ptr:=c.a.dest) (a:=c.a.dest+16) (word:=x) e
    (.Regidx 16) (.Regidx 14) 16 rfl ok157 (e.writeAligned _ ok157) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p157_14)) (reg16 _ _ ((prepare_read (by decide)).trans p157_16)) rfl
  have r157 : Recorded c (event c.base 157 (some (c.a.dest+16,8))) m157 m158 := by
    apply h157.recorded
    change event c.base 157 ((m157.regs.get? .x14).map fun a => (a+16#64,8)) = _
    rw [p157_14]; rfl
  have p158_2 : m158.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok158 : c.access (c.frame+136) 8 := ⟨rfl,(.inl ⟨136,by decide,by decide,by decide,rfl⟩)⟩
  have value158 : loadWord p m158 (c.frame+136) = y := by
    rw [readView]
    simp only [m158,m157,m156,m155,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+136) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit157 y hx))))]
    exact val156
  let m159 := advanceRegister c.base 158 m158 .x16 (y)
  obtain ⟨h158,l159⟩ := l158.load (j:=159) (ptr:=c.frame) (a:=c.frame+136) (word:=y) e
    (.Regidx 2) (.Regidx 16) 136 .x16 id rfl ok158 (e.readAligned _ _ ok158) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p158_2)) value158 put16 rfl (by decide) rfl
  have r158 : Recorded c (event c.base 158 (some (c.frame+136,8))) m158 m159 := by
    apply h158.recorded
    change event c.base 158 ((m158.regs.get? .x2).map fun a => (a+136#64,8)) = _
    rw [p158_2]; rfl
  have p159_14 : m159.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p159_16 : m159.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok159 : c.writable (c.a.dest+24) := (.inr fit159)
  let m160 := storeAdvanced p c.base 159 m159 (c.a.dest+24) (y)
  obtain ⟨h159,l160⟩ := l159.store (j:=160) (ptr:=c.a.dest) (a:=c.a.dest+24) (word:=y) e
    (.Regidx 16) (.Regidx 14) 24 rfl ok159 (e.writeAligned _ ok159) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p159_14)) (reg16 _ _ ((prepare_read (by decide)).trans p159_16)) rfl
  have r159 : Recorded c (event c.base 159 (some (c.a.dest+24,8))) m159 m160 := by
    apply h159.recorded
    change event c.base 159 ((m159.regs.get? .x14).map fun a => (a+24#64,8)) = _
    rw [p159_14]; rfl
  have p160_2 : m160.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m160,m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok160 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value160 : loadWord p m160 (c.frame+128) = v := by
    rw [readView]
    simp only [m160,m159,m158,m157,m156,m155,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=c.a.dest+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit159 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit157 y hx))))]
    exact val158
  let m161 := advanceRegister c.base 160 m160 .x16 (v)
  obtain ⟨h160,l161⟩ := l160.load (j:=161) (ptr:=c.frame) (a:=c.frame+128) (word:=v) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok160 (e.readAligned _ _ ok160) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p160_2)) value160 put16 rfl (by decide) rfl
  have r160 : Recorded c (event c.base 160 (some (c.frame+128,8))) m160 m161 := by
    apply h160.recorded
    change event c.base 160 ((m160.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p160_2]; rfl
  have p161_14 : m161.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m161,m160,m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p161_16 : m161.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m161,m160,m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok161 : c.writable (c.a.dest+32) := (.inr fit161)
  let m162 := storeAdvanced p c.base 161 m161 (c.a.dest+32) (v)
  obtain ⟨h161,l162⟩ := l161.store (j:=162) (ptr:=c.a.dest) (a:=c.a.dest+32) (word:=v) e
    (.Regidx 16) (.Regidx 14) 32 rfl ok161 (e.writeAligned _ ok161) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p161_14)) (reg16 _ _ ((prepare_read (by decide)).trans p161_16)) rfl
  have r161 : Recorded c (event c.base 161 (some (c.a.dest+32,8))) m161 m162 := by
    apply h161.recorded
    change event c.base 161 ((m161.regs.get? .x14).map fun a => (a+32#64,8)) = _
    rw [p161_14]; rfl
  have fr156 : Same c p s m156 := Same.advance h.frame c.base 155 .x14 (c.a.dest)
  have fr157 : Same c p s m157 := Same.advance fr156 c.base 156 .x16 (x)
  have fr158 : Same c p s m158 := store_frame e fr157 ok157
  have fr159 : Same c p s m159 := Same.advance fr158 c.base 158 .x16 (y)
  have fr160 : Same c p s m160 := store_frame e fr159 ok159
  have fr161 : Same c p s m161 := Same.advance fr160 c.base 160 .x16 (v)
  have fr162 : Same c p s m162 := store_frame e fr161 ok161
  have mem : view p m162 = ((((view p t).write64 (c.a.dest+16) (x)).write64 (c.a.dest+24) (y)).write64 (c.a.dest+32) (v)) := by
    simp only [m162,m161,m160,m159,m158,m157,m156,m155,kept_view,store_view e]
  have saved : Slots c s (view p m162) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit161 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit159 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit157 y hx))))]
  refine ⟨m162,(r155 (r156 (r157 (r158 (r159 (r160 (r161 (.done _)))))))),⟨⟨l162.stable,fr162,saved⟩,l162.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m162,m161,m160,m159,m158,m157,m156,m155,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem groupWords (e : Boundary c p s)
    (h : At c p s t (c.base+648))
    (in4 : t.regs.get? .x14 = some (c.a.dest))
    (val160 : (view p t).read64 (c.frame+72) = x)
    (fit163 : c.a.editWord (c.a.dest+40))
    (val162 : (view p t).read64 (c.frame+80) = y)
    (fit165 : c.a.editWord (c.a.dest+48))
    (val164 : (view p t).read64 (c.frame+112) = v)
    (fit167 : c.a.editWord (c.a.dest+64)) :
    ∃ u, Segment c.base c.caller t (groupWordsEvents c) u ∧ At c p s u (c.base+672) ∧
      (view p u) = ((((view p t).write64 (c.a.dest+40) (x)).write64 (c.a.dest+48) (y)).write64 (c.a.dest+64) (v)) ∧
      u.regs.get? .x14 = some (c.a.dest) ∧
      u.regs.get? .x16 = some (v) := by
  let m162 := t
  have l162 : Live c p s m162 162 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p162_2 : m162.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok162 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value162 : loadWord p m162 (c.frame+72) = x := by
    rw [readView]
    simp only [m162,kept_view,store_view e]
    exact val160
  let m163 := advanceRegister c.base 162 m162 .x16 (x)
  obtain ⟨h162,l163⟩ := l162.load (j:=163) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 2) (.Regidx 16) 72 .x16 id rfl ok162 (e.readAligned _ _ ok162) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p162_2)) value162 put16 rfl (by decide) rfl
  have r162 : Recorded c (event c.base 162 (some (c.frame+72,8))) m162 m163 := by
    apply h162.recorded
    change event c.base 162 ((m162.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p162_2]; rfl
  have p163_14 : m163.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p163_16 : m163.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok163 : c.writable (c.a.dest+40) := (.inr fit163)
  let m164 := storeAdvanced p c.base 163 m163 (c.a.dest+40) (x)
  obtain ⟨h163,l164⟩ := l163.store (j:=164) (ptr:=c.a.dest) (a:=c.a.dest+40) (word:=x) e
    (.Regidx 16) (.Regidx 14) 40 rfl ok163 (e.writeAligned _ ok163) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p163_14)) (reg16 _ _ ((prepare_read (by decide)).trans p163_16)) rfl
  have r163 : Recorded c (event c.base 163 (some (c.a.dest+40,8))) m163 m164 := by
    apply h163.recorded
    change event c.base 163 ((m163.regs.get? .x14).map fun a => (a+40#64,8)) = _
    rw [p163_14]; rfl
  have p164_2 : m164.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m164,m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok164 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value164 : loadWord p m164 (c.frame+80) = y := by
    rw [readView]
    simp only [m164,m163,m162,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit163 y hx))))]
    exact val162
  let m165 := advanceRegister c.base 164 m164 .x16 (y)
  obtain ⟨h164,l165⟩ := l164.load (j:=165) (ptr:=c.frame) (a:=c.frame+80) (word:=y) e
    (.Regidx 2) (.Regidx 16) 80 .x16 id rfl ok164 (e.readAligned _ _ ok164) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p164_2)) value164 put16 rfl (by decide) rfl
  have r164 : Recorded c (event c.base 164 (some (c.frame+80,8))) m164 m165 := by
    apply h164.recorded
    change event c.base 164 ((m164.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p164_2]; rfl
  have p165_14 : m165.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m165,m164,m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p165_16 : m165.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m165,m164,m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok165 : c.writable (c.a.dest+48) := (.inr fit165)
  let m166 := storeAdvanced p c.base 165 m165 (c.a.dest+48) (y)
  obtain ⟨h165,l166⟩ := l165.store (j:=166) (ptr:=c.a.dest) (a:=c.a.dest+48) (word:=y) e
    (.Regidx 16) (.Regidx 14) 48 rfl ok165 (e.writeAligned _ ok165) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p165_14)) (reg16 _ _ ((prepare_read (by decide)).trans p165_16)) rfl
  have r165 : Recorded c (event c.base 165 (some (c.a.dest+48,8))) m165 m166 := by
    apply h165.recorded
    change event c.base 165 ((m165.regs.get? .x14).map fun a => (a+48#64,8)) = _
    rw [p165_14]; rfl
  have p166_2 : m166.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m166,m165,m164,m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok166 : c.access (c.frame+112) 8 := ⟨rfl,(.inl ⟨112,by decide,by decide,by decide,rfl⟩)⟩
  have value166 : loadWord p m166 (c.frame+112) = v := by
    rw [readView]
    simp only [m166,m165,m164,m163,m162,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+112) (keepStore _ _ (p:=c.a.dest+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨112,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit165 y hx)))), Unchanged.whole (p:=c.frame+112) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨112,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit163 y hx))))]
    exact val164
  let m167 := advanceRegister c.base 166 m166 .x16 (v)
  obtain ⟨h166,l167⟩ := l166.load (j:=167) (ptr:=c.frame) (a:=c.frame+112) (word:=v) e
    (.Regidx 2) (.Regidx 16) 112 .x16 id rfl ok166 (e.readAligned _ _ ok166) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p166_2)) value166 put16 rfl (by decide) rfl
  have r166 : Recorded c (event c.base 166 (some (c.frame+112,8))) m166 m167 := by
    apply h166.recorded
    change event c.base 166 ((m166.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p166_2]; rfl
  have p167_14 : m167.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p167_16 : m167.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok167 : c.writable (c.a.dest+64) := (.inr fit167)
  let m168 := storeAdvanced p c.base 167 m167 (c.a.dest+64) (v)
  obtain ⟨h167,l168⟩ := l167.store (j:=168) (ptr:=c.a.dest) (a:=c.a.dest+64) (word:=v) e
    (.Regidx 16) (.Regidx 14) 64 rfl ok167 (e.writeAligned _ ok167) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p167_14)) (reg16 _ _ ((prepare_read (by decide)).trans p167_16)) rfl
  have r167 : Recorded c (event c.base 167 (some (c.a.dest+64,8))) m167 m168 := by
    apply h167.recorded
    change event c.base 167 ((m167.regs.get? .x14).map fun a => (a+64#64,8)) = _
    rw [p167_14]; rfl
  have fr163 : Same c p s m163 := Same.advance h.frame c.base 162 .x16 (x)
  have fr164 : Same c p s m164 := store_frame e fr163 ok163
  have fr165 : Same c p s m165 := Same.advance fr164 c.base 164 .x16 (y)
  have fr166 : Same c p s m166 := store_frame e fr165 ok165
  have fr167 : Same c p s m167 := Same.advance fr166 c.base 166 .x16 (v)
  have fr168 : Same c p s m168 := store_frame e fr167 ok167
  have mem : view p m168 = ((((view p t).write64 (c.a.dest+40) (x)).write64 (c.a.dest+48) (y)).write64 (c.a.dest+64) (v)) := by
    simp only [m168,m167,m166,m165,m164,m163,m162,kept_view,store_view e]
  have saved : Slots c s (view p m168) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit167 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit165 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit163 y hx))))]
  refine ⟨m168,(r162 (r163 (r164 (r165 (r166 (r167 (.done _))))))),⟨⟨l168.stable,fr168,saved⟩,l168.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m168,m167,m166,m165,m164,m163,m162,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.RpcPartial.RISCV64
