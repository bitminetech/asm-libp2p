import Models.RpcSubRISCV64Updates
import Proofs.RpcSubRISCV64Scratch
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem readBit (e : Boundary c p s)
    (h : At c p s t (c.base+588))
    (val147 : (view p t).read64 (c.frame+72) = x) :
    ∃ u, Segment c.base c.caller t (readBitEvents c) u ∧ At c p s u (c.base+592) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some (x) := by
  let m147 := t
  have l147 : Live c p s m147 147 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p147_2 : m147.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok147 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value147 : loadWord p m147 (c.frame+72) = x := by
    rw [readView]
    simp only [m147,kept_view,store_view e]
    exact val147
  let m148 := advanceRegister c.base 147 m147 .x16 (x)
  obtain ⟨h147,l148⟩ := l147.load (j:=148) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 2) (.Regidx 16) 72 .x16 id rfl ok147 (e.readAligned _ _ ok147) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p147_2)) value147 put16 rfl (by decide) rfl
  have r147 : Recorded c (event c.base 147 (some (c.frame+72,8))) m147 m148 := by
    apply h147.recorded
    change event c.base 147 ((m147.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p147_2]; rfl
  have fr148 : Same c p s m148 := Same.advance h.frame c.base 147 .x16 (x)
  have mem : view p m148 = (view p t) := by
    simp only [m148,m147,kept_view,store_view e]
  have saved : Slots c s (view p m148) := by
    simp only [mem]
    exact h.saved
  refine ⟨m148,(r147 (.done _)),⟨⟨l148.stable,fr148,saved⟩,l148.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m148,m147,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem readIndex (e : Boundary c p s)
    (h : At c p s t (c.base+596))
    (val149 : (view p t).read64 (c.frame+464) = x) :
    ∃ u, Segment c.base c.caller t (readIndexEvents c) u ∧ At c p s u (c.base+600) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some (x) := by
  let m149 := t
  have l149 : Live c p s m149 149 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p149_2 : m149.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok149 : c.access (c.frame+464) 8 := ⟨rfl,(.inl ⟨464,by decide,by decide,by decide,rfl⟩)⟩
  have value149 : loadWord p m149 (c.frame+464) = x := by
    rw [readView]
    simp only [m149,kept_view,store_view e]
    exact val149
  let m150 := advanceRegister c.base 149 m149 .x16 (x)
  obtain ⟨h149,l150⟩ := l149.load (j:=150) (ptr:=c.frame) (a:=c.frame+464) (word:=x) e
    (.Regidx 2) (.Regidx 16) 464 .x16 id rfl ok149 (e.readAligned _ _ ok149) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p149_2)) value149 put16 rfl (by decide) rfl
  have r149 : Recorded c (event c.base 149 (some (c.frame+464,8))) m149 m150 := by
    apply h149.recorded
    change event c.base 149 ((m149.regs.get? .x2).map fun a => (a+464#64,8)) = _
    rw [p149_2]; rfl
  have fr150 : Same c p s m150 := Same.advance h.frame c.base 149 .x16 (x)
  have mem : view p m150 = (view p t) := by
    simp only [m150,m149,kept_view,store_view e]
  have saved : Slots c s (view p m150) := by
    simp only [mem]
    exact h.saved
  refine ⟨m150,(r149 (.done _)),⟨⟨l150.stable,fr150,saved⟩,l150.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem initRow (e : Boundary c p s)
    (h : At c p s t (c.base+608))
    (val151 : (view p t).read64 (c.frame+104) = x)
    (fit154 : c.a.editWord (x))
    (fit156 : c.a.editWord (x+8))
    (val156 : (view p t).read64 (c.frame+128) = y)
    (fit158 : c.a.editWord (x+16))
    (val158 : (view p t).read64 (c.frame+200) = v)
    (fit160 : c.a.editWord (x+24)) :
    ∃ u, Segment c.base c.caller t (initRowEvents c x) u ∧ At c p s u (c.base+644) ∧
      (view p u) = (((((view p t).write64 (x) ((1#64))).write64 (x+8) ((0#64))).write64 (x+16) (y)).write64 (x+24) (v)) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x17 = some ((0#64)) := by
  let m152 := t
  have l152 : Live c p s m152 152 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p152_2 : m152.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok152 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value152 : loadWord p m152 (c.frame+104) = x := by
    rw [readView]
    simp only [m152,kept_view,store_view e]
    exact val151
  let m153 := advanceRegister c.base 152 m152 .x14 (x)
  obtain ⟨h152,l153⟩ := l152.load (j:=153) (ptr:=c.frame) (a:=c.frame+104) (word:=x) e
    (.Regidx 2) (.Regidx 14) 104 .x14 id rfl ok152 (e.readAligned _ _ ok152) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p152_2)) value152 put14 rfl (by decide) rfl
  have r152 : Recorded c (event c.base 152 (some (c.frame+104,8))) m152 m153 := by
    apply h152.recorded
    change event c.base 152 ((m152.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p152_2]; rfl
  have ex153 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 153 m153) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 1
    rfl (put17 _ _)
  let m154 := advanceRegister c.base 153 m153 .x17 ((1#64))
  obtain ⟨h153,l154⟩ := l153.writeReg (j:=154) e .x17 ((1#64)) rfl (by decide) rfl ex153
  have r153 : Recorded c (event c.base 153) m153 m154 := h153.recorded rfl
  have p154_14 : m154.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p154_17 : m154.regs.get? .x17 = some ((1#64)) := by
    simp (disch := decide) only [m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok154 : c.writable (x) := (.inr fit154)
  let m155 := storeAdvanced p c.base 154 m154 (x) ((1#64))
  obtain ⟨h154,l155⟩ := l154.store (j:=155) (ptr:=x) (a:=x) (word:=(1#64)) e
    (.Regidx 17) (.Regidx 14) 0 rfl ok154 (e.writeAligned _ ok154) (by change x + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p154_14)) (reg17 _ _ ((prepare_read (by decide)).trans p154_17)) rfl
  have r154 : Recorded c (event c.base 154 (some (x,8))) m154 m155 := by
    apply h154.recorded
    change event c.base 154 ((m154.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p154_14]; simp
  have ex155 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 155 m155) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 0
    rfl (put17 _ _)
  have same155 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same155] at ex155
  let m156 := advanceRegister c.base 155 m155 .x17 ((0#64))
  obtain ⟨h155,l156⟩ := l155.writeReg (j:=156) e .x17 ((0#64)) rfl (by decide) rfl ex155
  have r155 : Recorded c (event c.base 155) m155 m156 := h155.recorded rfl
  have p156_14 : m156.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p156_17 : m156.regs.get? .x17 = some ((0#64)) := by
    simp (disch := decide) only [m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok156 : c.writable (x+8) := (.inr fit156)
  let m157 := storeAdvanced p c.base 156 m156 (x+8) ((0#64))
  obtain ⟨h156,l157⟩ := l156.store (j:=157) (ptr:=x) (a:=x+8) (word:=(0#64)) e
    (.Regidx 17) (.Regidx 14) 8 rfl ok156 (e.writeAligned _ ok156) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p156_14)) (reg17 _ _ ((prepare_read (by decide)).trans p156_17)) rfl
  have r156 : Recorded c (event c.base 156 (some (x+8,8))) m156 m157 := by
    apply h156.recorded
    change event c.base 156 ((m156.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p156_14]; rfl
  have p157_2 : m157.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok157 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value157 : loadWord p m157 (c.frame+128) = y := by
    rw [readView]
    simp only [m157,m156,m155,m154,m153,m152,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit156 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit154 y hx))))]
    exact val156
  let m158 := advanceRegister c.base 157 m157 .x16 (y)
  obtain ⟨h157,l158⟩ := l157.load (j:=158) (ptr:=c.frame) (a:=c.frame+128) (word:=y) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok157 (e.readAligned _ _ ok157) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p157_2)) value157 put16 rfl (by decide) rfl
  have r157 : Recorded c (event c.base 157 (some (c.frame+128,8))) m157 m158 := by
    apply h157.recorded
    change event c.base 157 ((m157.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p157_2]; rfl
  have p158_14 : m158.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p158_16 : m158.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok158 : c.writable (x+16) := (.inr fit158)
  let m159 := storeAdvanced p c.base 158 m158 (x+16) (y)
  obtain ⟨h158,l159⟩ := l158.store (j:=159) (ptr:=x) (a:=x+16) (word:=y) e
    (.Regidx 16) (.Regidx 14) 16 rfl ok158 (e.writeAligned _ ok158) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p158_14)) (reg16 _ _ ((prepare_read (by decide)).trans p158_16)) rfl
  have r158 : Recorded c (event c.base 158 (some (x+16,8))) m158 m159 := by
    apply h158.recorded
    change event c.base 158 ((m158.regs.get? .x14).map fun a => (a+16#64,8)) = _
    rw [p158_14]; rfl
  have p159_2 : m159.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok159 : c.access (c.frame+200) 8 := ⟨rfl,(.inl ⟨200,by decide,by decide,by decide,rfl⟩)⟩
  have value159 : loadWord p m159 (c.frame+200) = v := by
    rw [readView]
    simp only [m159,m158,m157,m156,m155,m154,m153,m152,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+200) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit158 y hx)))), Unchanged.whole (p:=c.frame+200) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit156 y hx)))), Unchanged.whole (p:=c.frame+200) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit154 y hx))))]
    exact val158
  let m160 := advanceRegister c.base 159 m159 .x16 (v)
  obtain ⟨h159,l160⟩ := l159.load (j:=160) (ptr:=c.frame) (a:=c.frame+200) (word:=v) e
    (.Regidx 2) (.Regidx 16) 200 .x16 id rfl ok159 (e.readAligned _ _ ok159) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p159_2)) value159 put16 rfl (by decide) rfl
  have r159 : Recorded c (event c.base 159 (some (c.frame+200,8))) m159 m160 := by
    apply h159.recorded
    change event c.base 159 ((m159.regs.get? .x2).map fun a => (a+200#64,8)) = _
    rw [p159_2]; rfl
  have p160_14 : m160.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p160_16 : m160.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok160 : c.writable (x+24) := (.inr fit160)
  let m161 := storeAdvanced p c.base 160 m160 (x+24) (v)
  obtain ⟨h160,l161⟩ := l160.store (j:=161) (ptr:=x) (a:=x+24) (word:=v) e
    (.Regidx 16) (.Regidx 14) 24 rfl ok160 (e.writeAligned _ ok160) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p160_14)) (reg16 _ _ ((prepare_read (by decide)).trans p160_16)) rfl
  have r160 : Recorded c (event c.base 160 (some (x+24,8))) m160 m161 := by
    apply h160.recorded
    change event c.base 160 ((m160.regs.get? .x14).map fun a => (a+24#64,8)) = _
    rw [p160_14]; rfl
  have fr153 : Same c p s m153 := Same.advance h.frame c.base 152 .x14 (x)
  have fr154 : Same c p s m154 := Same.advance fr153 c.base 153 .x17 ((1#64))
  have fr155 : Same c p s m155 := store_frame e fr154 ok154
  have fr156 : Same c p s m156 := Same.advance fr155 c.base 155 .x17 ((0#64))
  have fr157 : Same c p s m157 := store_frame e fr156 ok156
  have fr158 : Same c p s m158 := Same.advance fr157 c.base 157 .x16 (y)
  have fr159 : Same c p s m159 := store_frame e fr158 ok158
  have fr160 : Same c p s m160 := Same.advance fr159 c.base 159 .x16 (v)
  have fr161 : Same c p s m161 := store_frame e fr160 ok160
  have mem : view p m161 = (((((view p t).write64 (x) ((1#64))).write64 (x+8) ((0#64))).write64 (x+16) (y)).write64 (x+24) (v)) := by
    simp only [m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,kept_view,store_view e]
  have saved : Slots c s (view p m161) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit160 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit158 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit156 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit154 y hx))))]
  refine ⟨m161,(r152 (r153 (r154 (r155 (r156 (r157 (r158 (r159 (r160 (.done _)))))))))),⟨⟨l161.stable,fr161,saved⟩,l161.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m161,m160,m159,m158,m157,m156,m155,m154,m153,m152,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem startClear (e : Boundary c p s)
    (h : At c p s t (c.base+644))
    (in4 : t.regs.get? .x14 = some (x))
    (in7 : t.regs.get? .x17 = some (y)) :
    ∃ u, Segment c.base c.caller t (startClearEvents c) u ∧ At c p s u (c.base+656) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((x + 32)) ∧
      u.regs.get? .x16 = some ((53#64)) ∧
      u.regs.get? .x17 = some (y) := by
  let m161 := t
  have l161 : Live c p s m161 161 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p161_14 : m161.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ex161 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 161 m161) _ (.Regidx 14) (.Regidx 15) .ADDI (x) 0
    (reg14 _ _ ((prepare_read (by decide)).trans p161_14)) (put15 _ _)
  have same161 : BehaviourPenalty.RISCV64.immediateResult .ADDI (x) 0 = x := by
    change x + 0#64 = _
    simp
  rw [same161] at ex161
  let m162 := advanceRegister c.base 161 m161 .x15 (x)
  obtain ⟨h161,l162⟩ := l161.writeReg (j:=162) e .x15 (x) rfl (by decide) rfl ex161
  have r161 : Recorded c (event c.base 161) m161 m162 := h161.recorded rfl
  have p162_15 : m162.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]
  have ex162 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 162 m162) _ (.Regidx 15) (.Regidx 15) .ADDI (x) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p162_15)) (put15 _ _)
  let m163 := advanceRegister c.base 162 m162 .x15 ((x + 32))
  obtain ⟨h162,l163⟩ := l162.writeReg (j:=163) e .x15 ((x + 32)) rfl (by decide) rfl ex162
  have r162 : Recorded c (event c.base 162) m162 m163 := h162.recorded rfl
  have ex163 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 163 m163) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 53
    rfl (put16 _ _)
  let m164 := advanceRegister c.base 163 m163 .x16 ((53#64))
  obtain ⟨h163,l164⟩ := l163.writeReg (j:=164) e .x16 ((53#64)) rfl (by decide) rfl ex163
  have r163 : Recorded c (event c.base 163) m163 m164 := h163.recorded rfl
  have fr162 : Same c p s m162 := Same.advance h.frame c.base 161 .x15 (x)
  have fr163 : Same c p s m163 := Same.advance fr162 c.base 162 .x15 ((x + 32))
  have fr164 : Same c p s m164 := Same.advance fr163 c.base 163 .x16 ((53#64))
  have mem : view p m164 = (view p t) := by
    simp only [m164,m163,m162,m161,kept_view,store_view e]
  have saved : Slots c s (view p m164) := by
    simp only [mem]
    exact h.saved
  refine ⟨m164,(r161 (r162 (r163 (.done _)))),⟨⟨l164.stable,fr164,saved⟩,l164.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m164,m163,m162,m161,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in7]


end Libp2p.RpcSub.RISCV64
