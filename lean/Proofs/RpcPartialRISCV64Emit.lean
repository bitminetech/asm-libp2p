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

theorem metadataOffset (e : Boundary c p s)
    (h : At c p s t (c.base+676))
    (in4 : t.regs.get? .x14 = some (c.a.dest))
    (val167 : (view p t).read64 (c.frame+104) = x)
    (fit170 : c.a.editWord (c.a.dest+56)) :
    ∃ u, Segment c.base c.caller t (metadataOffsetEvents c) u ∧ At c p s u (c.base+684) ∧
      (view p u) = ((view p t).write64 (c.a.dest+56) (x)) ∧
      u.regs.get? .x14 = some (c.a.dest) ∧
      u.regs.get? .x17 = some (x) := by
  let m169 := t
  have l169 : Live c p s m169 169 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p169_2 : m169.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok169 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value169 : loadWord p m169 (c.frame+104) = x := by
    rw [readView]
    simp only [m169,kept_view,store_view e]
    exact val167
  let m170 := advanceRegister c.base 169 m169 .x17 (x)
  obtain ⟨h169,l170⟩ := l169.load (j:=170) (ptr:=c.frame) (a:=c.frame+104) (word:=x) e
    (.Regidx 2) (.Regidx 17) 104 .x17 id rfl ok169 (e.readAligned _ _ ok169) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p169_2)) value169 put17 rfl (by decide) rfl
  have r169 : Recorded c (event c.base 169 (some (c.frame+104,8))) m169 m170 := by
    apply h169.recorded
    change event c.base 169 ((m169.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p169_2]; rfl
  have p170_14 : m170.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p170_17 : m170.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok170 : c.writable (c.a.dest+56) := (.inr fit170)
  let m171 := storeAdvanced p c.base 170 m170 (c.a.dest+56) (x)
  obtain ⟨h170,l171⟩ := l170.store (j:=171) (ptr:=c.a.dest) (a:=c.a.dest+56) (word:=x) e
    (.Regidx 17) (.Regidx 14) 56 rfl ok170 (e.writeAligned _ ok170) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p170_14)) (reg17 _ _ ((prepare_read (by decide)).trans p170_17)) rfl
  have r170 : Recorded c (event c.base 170 (some (c.a.dest+56,8))) m170 m171 := by
    apply h170.recorded
    change event c.base 170 ((m170.regs.get? .x14).map fun a => (a+56#64,8)) = _
    rw [p170_14]; rfl
  have fr170 : Same c p s m170 := Same.advance h.frame c.base 169 .x17 (x)
  have fr171 : Same c p s m171 := store_frame e fr170 ok170
  have mem : view p m171 = ((view p t).write64 (c.a.dest+56) (x)) := by
    simp only [m171,m170,m169,kept_view,store_view e]
  have saved : Slots c s (view p m171) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit170 y hx))))]
  refine ⟨m171,(r169 (r170 (.done _))),⟨⟨l171.stable,fr171,saved⟩,l171.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem messageSize (e : Boundary c p s)
    (h : At c p s t (c.base+684))
    (in4 : t.regs.get? .x14 = some (c.a.dest))
    (val170 : (view p t).read64 (c.frame+96) = x)
    (fit172 : c.a.editWord (c.a.dest+80)) :
    ∃ u, Segment c.base c.caller t (messageSizeEvents c) u ∧ At c p s u (c.base+692) ∧
      (view p u) = ((view p t).write64 (c.a.dest+80) (x)) ∧
      u.regs.get? .x14 = some (c.a.dest) ∧
      u.regs.get? .x16 = some (x) := by
  let m171 := t
  have l171 : Live c p s m171 171 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p171_2 : m171.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok171 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value171 : loadWord p m171 (c.frame+96) = x := by
    rw [readView]
    simp only [m171,kept_view,store_view e]
    exact val170
  let m172 := advanceRegister c.base 171 m171 .x16 (x)
  obtain ⟨h171,l172⟩ := l171.load (j:=172) (ptr:=c.frame) (a:=c.frame+96) (word:=x) e
    (.Regidx 2) (.Regidx 16) 96 .x16 id rfl ok171 (e.readAligned _ _ ok171) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p171_2)) value171 put16 rfl (by decide) rfl
  have r171 : Recorded c (event c.base 171 (some (c.frame+96,8))) m171 m172 := by
    apply h171.recorded
    change event c.base 171 ((m171.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p171_2]; rfl
  have p172_14 : m172.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p172_16 : m172.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m172,m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok172 : c.writable (c.a.dest+80) := (.inr fit172)
  let m173 := storeAdvanced p c.base 172 m172 (c.a.dest+80) (x)
  obtain ⟨h172,l173⟩ := l172.store (j:=173) (ptr:=c.a.dest) (a:=c.a.dest+80) (word:=x) e
    (.Regidx 16) (.Regidx 14) 80 rfl ok172 (e.writeAligned _ ok172) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p172_14)) (reg16 _ _ ((prepare_read (by decide)).trans p172_16)) rfl
  have r172 : Recorded c (event c.base 172 (some (c.a.dest+80,8))) m172 m173 := by
    apply h172.recorded
    change event c.base 172 ((m172.regs.get? .x14).map fun a => (a+80#64,8)) = _
    rw [p172_14]; rfl
  have fr172 : Same c p s m172 := Same.advance h.frame c.base 171 .x16 (x)
  have fr173 : Same c p s m173 := store_frame e fr172 ok172
  have mem : view p m173 = ((view p t).write64 (c.a.dest+80) (x)) := by
    simp only [m173,m172,m171,kept_view,store_view e]
  have saved : Slots c s (view p m173) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+80) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit172 y hx))))]
  refine ⟨m173,(r171 (r172 (.done _))),⟨⟨l173.stable,fr173,saved⟩,l173.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m173,m172,m171,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem messageOffset (e : Boundary c p s)
    (h : At c p s t (c.base+696))
    (in4 : t.regs.get? .x14 = some (c.a.dest))
    (val173 : (view p t).read64 (c.frame+88) = x)
    (fit175 : c.a.editWord (c.a.dest+72)) :
    ∃ u, Segment c.base c.caller t (messageOffsetEvents c) u ∧ At c p s u (c.base+704) ∧
      (view p u) = ((view p t).write64 (c.a.dest+72) (x)) ∧
      u.regs.get? .x14 = some (c.a.dest) ∧
      u.regs.get? .x17 = some (x) := by
  let m174 := t
  have l174 : Live c p s m174 174 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p174_2 : m174.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok174 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value174 : loadWord p m174 (c.frame+88) = x := by
    rw [readView]
    simp only [m174,kept_view,store_view e]
    exact val173
  let m175 := advanceRegister c.base 174 m174 .x17 (x)
  obtain ⟨h174,l175⟩ := l174.load (j:=175) (ptr:=c.frame) (a:=c.frame+88) (word:=x) e
    (.Regidx 2) (.Regidx 17) 88 .x17 id rfl ok174 (e.readAligned _ _ ok174) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p174_2)) value174 put17 rfl (by decide) rfl
  have r174 : Recorded c (event c.base 174 (some (c.frame+88,8))) m174 m175 := by
    apply h174.recorded
    change event c.base 174 ((m174.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p174_2]; rfl
  have p175_14 : m175.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p175_17 : m175.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok175 : c.writable (c.a.dest+72) := (.inr fit175)
  let m176 := storeAdvanced p c.base 175 m175 (c.a.dest+72) (x)
  obtain ⟨h175,l176⟩ := l175.store (j:=176) (ptr:=c.a.dest) (a:=c.a.dest+72) (word:=x) e
    (.Regidx 17) (.Regidx 14) 72 rfl ok175 (e.writeAligned _ ok175) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p175_14)) (reg17 _ _ ((prepare_read (by decide)).trans p175_17)) rfl
  have r175 : Recorded c (event c.base 175 (some (c.a.dest+72,8))) m175 m176 := by
    apply h175.recorded
    change event c.base 175 ((m175.regs.get? .x14).map fun a => (a+72#64,8)) = _
    rw [p175_14]; rfl
  have fr175 : Same c p s m175 := Same.advance h.frame c.base 174 .x17 (x)
  have fr176 : Same c p s m176 := store_frame e fr175 ok175
  have mem : view p m176 = ((view p t).write64 (c.a.dest+72) (x)) := by
    simp only [m176,m175,m174,kept_view,store_view e]
  have saved : Slots c s (view p m176) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit175 y hx))))]
  refine ⟨m176,(r174 (r175 (.done _))),⟨⟨l176.stable,fr176,saved⟩,l176.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m176,m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem startName (e : Boundary c p s)
    (h : At c p s t (c.base+704))
    (in4 : t.regs.get? .x14 = some (c.a.dest))
    (val179 : (view p t).read64 (c.frame+128) = x) :
    ∃ u, Segment c.base c.caller t (startNameEvents c) u ∧ At c p s u (c.base+720) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.frame+208) ∧
      u.regs.get? .x15 = some ((c.a.dest + 88)) ∧
      u.regs.get? .x16 = some (x) := by
  let m176 := t
  have l176 : Live c p s m176 176 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p176_14 : m176.regs.get? .x14 = some (c.a.dest) := by
    simp (disch := decide) only [m176,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex176 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 176 m176) _ (.Regidx 14) (.Regidx 15) .ADDI (c.a.dest) 0
    (reg14 _ _ ((prepare_read (by decide)).trans p176_14)) (put15 _ _)
  have same176 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.dest) 0 = c.a.dest := by
    change c.a.dest + 0#64 = _
    simp
  rw [same176] at ex176
  let m177 := advanceRegister c.base 176 m176 .x15 (c.a.dest)
  obtain ⟨h176,l177⟩ := l176.writeReg (j:=177) e .x15 (c.a.dest) rfl (by decide) rfl ex176
  have r176 : Recorded c (event c.base 176) m176 m177 := h176.recorded rfl
  have p177_15 : m177.regs.get? .x15 = some (c.a.dest) := by
    simp (disch := decide) only [m177,m176,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex177 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 177 m177) _ (.Regidx 15) (.Regidx 15) .ADDI (c.a.dest) 88
    (reg15 _ _ ((prepare_read (by decide)).trans p177_15)) (put15 _ _)
  let m178 := advanceRegister c.base 177 m177 .x15 ((c.a.dest + 88))
  obtain ⟨h177,l178⟩ := l177.writeReg (j:=178) e .x15 ((c.a.dest + 88)) rfl (by decide) rfl ex177
  have r177 : Recorded c (event c.base 177) m177 m178 := h177.recorded rfl
  have p178_2 : m178.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m178,m177,m176,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex178 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 178 m178) _ (.Regidx 2) (.Regidx 14) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p178_2)) (put14 _ _)
  let m179 := advanceRegister c.base 178 m178 .x14 (c.frame+208)
  obtain ⟨h178,l179⟩ := l178.writeReg (j:=179) e .x14 (c.frame+208) rfl (by decide) rfl ex178
  have r178 : Recorded c (event c.base 178) m178 m179 := h178.recorded rfl
  have p179_2 : m179.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m179,m178,m177,m176,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok179 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value179 : loadWord p m179 (c.frame+128) = x := by
    rw [readView]
    simp only [m179,m178,m177,m176,kept_view,store_view e]
    exact val179
  let m180 := advanceRegister c.base 179 m179 .x16 (x)
  obtain ⟨h179,l180⟩ := l179.load (j:=180) (ptr:=c.frame) (a:=c.frame+128) (word:=x) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok179 (e.readAligned _ _ ok179) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p179_2)) value179 put16 rfl (by decide) rfl
  have r179 : Recorded c (event c.base 179 (some (c.frame+128,8))) m179 m180 := by
    apply h179.recorded
    change event c.base 179 ((m179.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p179_2]; rfl
  have fr177 : Same c p s m177 := Same.advance h.frame c.base 176 .x15 (c.a.dest)
  have fr178 : Same c p s m178 := Same.advance fr177 c.base 177 .x15 ((c.a.dest + 88))
  have fr179 : Same c p s m179 := Same.advance fr178 c.base 178 .x14 (c.frame+208)
  have fr180 : Same c p s m180 := Same.advance fr179 c.base 179 .x16 (x)
  have mem : view p m180 = (view p t) := by
    simp only [m180,m179,m178,m177,m176,kept_view,store_view e]
  have saved : Slots c s (view p m180) := by
    simp only [mem]
    exact h.saved
  refine ⟨m180,(r176 (r177 (r178 (r179 (.done _))))),⟨⟨l180.stable,fr180,saved⟩,l180.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m180,m179,m178,m177,m176,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem one (e : Boundary c p s)
    (h : At c p s t (c.base+744)) :
    ∃ u, Segment c.base c.caller t (oneEvents c) u ∧ At c p s u (c.base+748) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some ((1#64)) := by
  let m186 := t
  have l186 : Live c p s m186 186 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex186 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 186 m186) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 1
    rfl (put16 _ _)
  let m187 := advanceRegister c.base 186 m186 .x16 ((1#64))
  obtain ⟨h186,l187⟩ := l186.writeReg (j:=187) e .x16 ((1#64)) rfl (by decide) rfl ex186
  have r186 : Recorded c (event c.base 186) m186 m187 := h186.recorded rfl
  have fr187 : Same c p s m187 := Same.advance h.frame c.base 186 .x16 ((1#64))
  have mem : view p m187 = (view p t) := by
    simp only [m187,m186,kept_view,store_view e]
  have saved : Slots c s (view p m187) := by
    simp only [mem]
    exact h.saved
  refine ⟨m187,(r186 (.done _)),⟨⟨l187.stable,fr187,saved⟩,l187.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m187,m186,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem zeroResult (e : Boundary c p s)
    (h : At c p s t (c.base+752)) :
    ∃ u, Segment c.base c.caller t (zeroResultEvents c) u ∧ At c p s u (c.base+756) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some ((0#64)) := by
  let m188 := t
  have l188 : Live c p s m188 188 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex188 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 188 m188) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same188 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same188] at ex188
  let m189 := advanceRegister c.base 188 m188 .x16 ((0#64))
  obtain ⟨h188,l189⟩ := l188.writeReg (j:=189) e .x16 ((0#64)) rfl (by decide) rfl ex188
  have r188 : Recorded c (event c.base 188) m188 m189 := h188.recorded rfl
  have fr189 : Same c p s m189 := Same.advance h.frame c.base 188 .x16 ((0#64))
  have mem : view p m189 = (view p t) := by
    simp only [m189,m188,kept_view,store_view e]
  have saved : Slots c s (view p m189) := by
    simp only [mem]
    exact h.saved
  refine ⟨m189,(r188 (.done _)),⟨⟨l189.stable,fr189,saved⟩,l189.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m189,m188,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcPartial.RISCV64
