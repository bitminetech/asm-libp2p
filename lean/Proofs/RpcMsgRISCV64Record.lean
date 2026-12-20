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

theorem setHeader (e : Boundary c p s)
    (h : At c p s t (c.base+760))
    (val179 : (view p t).read64 (c.frame+96) = x)
    (val180 : (view p t).read64 (c.frame+104) = y)
    (fit196 : c.a.editWord (x)) :
    ∃ u, Segment c.base c.caller t (setHeaderEvents c x) u ∧ At c p s u (c.base+788) ∧
      (view p u) = ((view p t).write64 (x) (((y >>> 32) ||| ((1#64) <<< 32)))) ∧
      u.regs.get? .x14 = some (x) := by
  let m190 := t
  have l190 : Live c p s m190 190 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p190_2 : m190.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok190 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value190 : loadWord p m190 (c.frame+96) = x := by
    rw [readView]
    simp only [m190,kept_view,store_view e]
    exact val179
  let m191 := advanceRegister c.base 190 m190 .x14 (x)
  obtain ⟨h190,l191⟩ := l190.load (j:=191) (ptr:=c.frame) (a:=c.frame+96) (word:=x) e
    (.Regidx 2) (.Regidx 14) 96 .x14 id rfl ok190 (e.readAligned _ _ ok190) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p190_2)) value190 put14 rfl (by decide) rfl
  have r190 : Recorded c (event c.base 190 (some (c.frame+96,8))) m190 m191 := by
    apply h190.recorded
    change event c.base 190 ((m190.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p190_2]; rfl
  have p191_2 : m191.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok191 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value191 : loadWord p m191 (c.frame+104) = y := by
    rw [readView]
    simp only [m191,m190,kept_view,store_view e]
    exact val180
  let m192 := advanceRegister c.base 191 m191 .x15 (y)
  obtain ⟨h191,l192⟩ := l191.load (j:=192) (ptr:=c.frame) (a:=c.frame+104) (word:=y) e
    (.Regidx 2) (.Regidx 15) 104 .x15 id rfl ok191 (e.readAligned _ _ ok191) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p191_2)) value191 put15 rfl (by decide) rfl
  have r191 : Recorded c (event c.base 191 (some (c.frame+104,8))) m191 m192 := by
    apply h191.recorded
    change event c.base 191 ((m191.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p191_2]; rfl
  have p192_15 : m192.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex192 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 192 m192) _ (.Regidx 15) (.Regidx 15) .SRLI (y) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p192_15)) (put15 _ _)
  let m193 := advanceRegister c.base 192 m192 .x15 ((y >>> 32))
  obtain ⟨h192,l193⟩ := l192.writeReg (j:=193) e .x15 ((y >>> 32)) rfl (by decide) rfl ex192
  have r192 : Recorded c (event c.base 192) m192 m193 := h192.recorded rfl
  have ex193 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 193 m193) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 1
    rfl (put16 _ _)
  let m194 := advanceRegister c.base 193 m193 .x16 ((1#64))
  obtain ⟨h193,l194⟩ := l193.writeReg (j:=194) e .x16 ((1#64)) rfl (by decide) rfl ex193
  have r193 : Recorded c (event c.base 193) m193 m194 := h193.recorded rfl
  have p194_16 : m194.regs.get? .x16 = some ((1#64)) := by
    simp (disch := decide) only [m194,m193,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex194 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 194 m194) _ (.Regidx 16) (.Regidx 16) .SLLI ((1#64)) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p194_16)) (put16 _ _)
  let m195 := advanceRegister c.base 194 m194 .x16 (((1#64) <<< 32))
  obtain ⟨h194,l195⟩ := l194.writeReg (j:=195) e .x16 (((1#64) <<< 32)) rfl (by decide) rfl ex194
  have r194 : Recorded c (event c.base 194) m194 m195 := h194.recorded rfl
  have p195_15 : m195.regs.get? .x15 = some ((y >>> 32)) := by
    simp (disch := decide) only [m195,m194,m193,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p195_16 : m195.regs.get? .x16 = some (((1#64) <<< 32)) := by
    simp (disch := decide) only [m195,m194,m193,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex195 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 195 m195) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR ((y >>> 32)) (((1#64) <<< 32))
    (reg15 _ _ ((prepare_read (by decide)).trans p195_15)) (reg16 _ _ ((prepare_read (by decide)).trans p195_16)) (put15 _ _)
  let m196 := advanceRegister c.base 195 m195 .x15 (((y >>> 32) ||| ((1#64) <<< 32)))
  obtain ⟨h195,l196⟩ := l195.writeReg (j:=196) e .x15 (((y >>> 32) ||| ((1#64) <<< 32))) rfl (by decide) rfl ex195
  have r195 : Recorded c (event c.base 195) m195 m196 := h195.recorded rfl
  have p196_14 : m196.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m196,m195,m194,m193,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p196_15 : m196.regs.get? .x15 = some (((y >>> 32) ||| ((1#64) <<< 32))) := by
    simp (disch := decide) only [m196,m195,m194,m193,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok196 : c.writable (x) := (.inr fit196)
  let m197 := storeAdvanced p c.base 196 m196 (x) (((y >>> 32) ||| ((1#64) <<< 32)))
  obtain ⟨h196,l197⟩ := l196.store (j:=197) (ptr:=x) (a:=x) (word:=((y >>> 32) ||| ((1#64) <<< 32))) e
    (.Regidx 15) (.Regidx 14) 0 rfl ok196 (e.writeAligned _ ok196) (by change x + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p196_14)) (reg15 _ _ ((prepare_read (by decide)).trans p196_15)) rfl
  have r196 : Recorded c (event c.base 196 (some (x,8))) m196 m197 := by
    apply h196.recorded
    change event c.base 196 ((m196.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p196_14]; simp
  have fr191 : Same c p s m191 := Same.advance h.frame c.base 190 .x14 (x)
  have fr192 : Same c p s m192 := Same.advance fr191 c.base 191 .x15 (y)
  have fr193 : Same c p s m193 := Same.advance fr192 c.base 192 .x15 ((y >>> 32))
  have fr194 : Same c p s m194 := Same.advance fr193 c.base 193 .x16 ((1#64))
  have fr195 : Same c p s m195 := Same.advance fr194 c.base 194 .x16 (((1#64) <<< 32))
  have fr196 : Same c p s m196 := Same.advance fr195 c.base 195 .x15 (((y >>> 32) ||| ((1#64) <<< 32)))
  have fr197 : Same c p s m197 := store_frame e fr196 ok196
  have mem : view p m197 = ((view p t).write64 (x) (((y >>> 32) ||| ((1#64) <<< 32)))) := by
    simp only [m197,m196,m195,m194,m193,m192,m191,m190,kept_view,store_view e]
  have saved : Slots c s (view p m197) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit196 y hx))))]
  refine ⟨m197,(r190 (r191 (r192 (r193 (r194 (r195 (r196 (.done _)))))))),⟨⟨l197.stable,fr197,saved⟩,l197.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m197,m196,m195,m194,m193,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem setOwner (e : Boundary c p s)
    (h : At c p s t (c.base+788))
    (in4 : t.regs.get? .x14 = some (x))
    (fit198 : c.a.readWord (c.a.input))
    (val187 : (view p t).read64 (c.a.input) = word c.a.q.peer)
    (fit199 : c.a.editWord (x+8))
    (val189 : (view p t).read64 (c.frame+464) = y)
    (fit201 : c.a.editWord (x+16)) :
    ∃ u, Segment c.base c.caller t (setOwnerEvents c x) u ∧ At c p s u (c.base+808) ∧
      (view p u) = (((view p t).write64 (x+8) (word c.a.q.peer)).write64 (x+16) (y)) ∧
      u.regs.get? .x14 = some (x) := by
  let m197 := t
  have l197 : Live c p s m197 197 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p197_2 : m197.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok197 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value197 : loadWord p m197 (c.frame+24) = c.a.input := by
    rw [readView]
    simp only [m197,kept_view,store_view e]
    exact h.saved.input
  let m198 := advanceRegister c.base 197 m197 .x11 (c.a.input)
  obtain ⟨h197,l198⟩ := l197.load (j:=198) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok197 (e.readAligned _ _ ok197) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p197_2)) value197 put11 rfl (by decide) rfl
  have r197 : Recorded c (event c.base 197 (some (c.frame+24,8))) m197 m198 := by
    apply h197.recorded
    change event c.base 197 ((m197.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p197_2]; rfl
  have p198_11 : m198.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m198,m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok198 : c.access (c.a.input) 8 := ⟨rfl,(.inr fit198)⟩
  have value198 : loadWord p m198 (c.a.input) = word c.a.q.peer := by
    rw [readView]
    simp only [m198,m197,kept_view,store_view e]
    exact val187
  let m199 := advanceRegister c.base 198 m198 .x15 (word c.a.q.peer)
  obtain ⟨h198,l199⟩ := l198.load (j:=199) (ptr:=c.a.input) (a:=c.a.input) (word:=word c.a.q.peer) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok198 (e.readAligned _ _ ok198) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p198_11)) value198 put15 rfl (by decide) rfl
  have r198 : Recorded c (event c.base 198 (some (c.a.input,8))) m198 m199 := by
    apply h198.recorded
    change event c.base 198 ((m198.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p198_11]; simp
  have p199_14 : m199.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m199,m198,m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p199_15 : m199.regs.get? .x15 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m199,m198,m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok199 : c.writable (x+8) := (.inr fit199)
  let m200 := storeAdvanced p c.base 199 m199 (x+8) (word c.a.q.peer)
  obtain ⟨h199,l200⟩ := l199.store (j:=200) (ptr:=x) (a:=x+8) (word:=word c.a.q.peer) e
    (.Regidx 15) (.Regidx 14) 8 rfl ok199 (e.writeAligned _ ok199) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p199_14)) (reg15 _ _ ((prepare_read (by decide)).trans p199_15)) rfl
  have r199 : Recorded c (event c.base 199 (some (x+8,8))) m199 m200 := by
    apply h199.recorded
    change event c.base 199 ((m199.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p199_14]; rfl
  have p200_2 : m200.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m200,m199,m198,m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok200 : c.access (c.frame+464) 8 := ⟨rfl,(.inl ⟨464,by decide,by decide,by decide,rfl⟩)⟩
  have value200 : loadWord p m200 (c.frame+464) = y := by
    rw [readView]
    simp only [m200,m199,m198,m197,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+464) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨464,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit199 y hx))))]
    exact val189
  let m201 := advanceRegister c.base 200 m200 .x15 (y)
  obtain ⟨h200,l201⟩ := l200.load (j:=201) (ptr:=c.frame) (a:=c.frame+464) (word:=y) e
    (.Regidx 2) (.Regidx 15) 464 .x15 id rfl ok200 (e.readAligned _ _ ok200) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p200_2)) value200 put15 rfl (by decide) rfl
  have r200 : Recorded c (event c.base 200 (some (c.frame+464,8))) m200 m201 := by
    apply h200.recorded
    change event c.base 200 ((m200.regs.get? .x2).map fun a => (a+464#64,8)) = _
    rw [p200_2]; rfl
  have p201_14 : m201.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m201,m200,m199,m198,m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p201_15 : m201.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m201,m200,m199,m198,m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok201 : c.writable (x+16) := (.inr fit201)
  let m202 := storeAdvanced p c.base 201 m201 (x+16) (y)
  obtain ⟨h201,l202⟩ := l201.store (j:=202) (ptr:=x) (a:=x+16) (word:=y) e
    (.Regidx 15) (.Regidx 14) 16 rfl ok201 (e.writeAligned _ ok201) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p201_14)) (reg15 _ _ ((prepare_read (by decide)).trans p201_15)) rfl
  have r201 : Recorded c (event c.base 201 (some (x+16,8))) m201 m202 := by
    apply h201.recorded
    change event c.base 201 ((m201.regs.get? .x14).map fun a => (a+16#64,8)) = _
    rw [p201_14]; rfl
  have fr198 : Same c p s m198 := Same.advance h.frame c.base 197 .x11 (c.a.input)
  have fr199 : Same c p s m199 := Same.advance fr198 c.base 198 .x15 (word c.a.q.peer)
  have fr200 : Same c p s m200 := store_frame e fr199 ok199
  have fr201 : Same c p s m201 := Same.advance fr200 c.base 200 .x15 (y)
  have fr202 : Same c p s m202 := store_frame e fr201 ok201
  have mem : view p m202 = (((view p t).write64 (x+8) (word c.a.q.peer)).write64 (x+16) (y)) := by
    simp only [m202,m201,m200,m199,m198,m197,kept_view,store_view e]
  have saved : Slots c s (view p m202) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit201 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit199 y hx))))]
  refine ⟨m202,(r197 (r198 (r199 (r200 (r201 (.done _)))))),⟨⟨l202.stable,fr202,saved⟩,l202.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m202,m201,m200,m199,m198,m197,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem setBody (e : Boundary c p s)
    (h : At c p s t (c.base+808))
    (in4 : t.regs.get? .x14 = some (x))
    (val191 : (view p t).read64 (c.frame+472) = y)
    (fit203 : c.a.editWord (x+24))
    (val193 : (view p t).read64 (c.frame+80) = v)
    (fit205 : c.a.editWord (x+32)) :
    ∃ u, Segment c.base c.caller t (setBodyEvents c x) u ∧ At c p s u (c.base+824) ∧
      (view p u) = (((view p t).write64 (x+24) (y)).write64 (x+32) (v)) ∧
      u.regs.get? .x14 = some (x) := by
  let m202 := t
  have l202 : Live c p s m202 202 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p202_2 : m202.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok202 : c.access (c.frame+472) 8 := ⟨rfl,(.inl ⟨472,by decide,by decide,by decide,rfl⟩)⟩
  have value202 : loadWord p m202 (c.frame+472) = y := by
    rw [readView]
    simp only [m202,kept_view,store_view e]
    exact val191
  let m203 := advanceRegister c.base 202 m202 .x15 (y)
  obtain ⟨h202,l203⟩ := l202.load (j:=203) (ptr:=c.frame) (a:=c.frame+472) (word:=y) e
    (.Regidx 2) (.Regidx 15) 472 .x15 id rfl ok202 (e.readAligned _ _ ok202) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p202_2)) value202 put15 rfl (by decide) rfl
  have r202 : Recorded c (event c.base 202 (some (c.frame+472,8))) m202 m203 := by
    apply h202.recorded
    change event c.base 202 ((m202.regs.get? .x2).map fun a => (a+472#64,8)) = _
    rw [p202_2]; rfl
  have p203_14 : m203.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m203,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p203_15 : m203.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m203,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok203 : c.writable (x+24) := (.inr fit203)
  let m204 := storeAdvanced p c.base 203 m203 (x+24) (y)
  obtain ⟨h203,l204⟩ := l203.store (j:=204) (ptr:=x) (a:=x+24) (word:=y) e
    (.Regidx 15) (.Regidx 14) 24 rfl ok203 (e.writeAligned _ ok203) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p203_14)) (reg15 _ _ ((prepare_read (by decide)).trans p203_15)) rfl
  have r203 : Recorded c (event c.base 203 (some (x+24,8))) m203 m204 := by
    apply h203.recorded
    change event c.base 203 ((m203.regs.get? .x14).map fun a => (a+24#64,8)) = _
    rw [p203_14]; rfl
  have p204_2 : m204.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m204,m203,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok204 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value204 : loadWord p m204 (c.frame+80) = v := by
    rw [readView]
    simp only [m204,m203,m202,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit203 y hx))))]
    exact val193
  let m205 := advanceRegister c.base 204 m204 .x15 (v)
  obtain ⟨h204,l205⟩ := l204.load (j:=205) (ptr:=c.frame) (a:=c.frame+80) (word:=v) e
    (.Regidx 2) (.Regidx 15) 80 .x15 id rfl ok204 (e.readAligned _ _ ok204) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p204_2)) value204 put15 rfl (by decide) rfl
  have r204 : Recorded c (event c.base 204 (some (c.frame+80,8))) m204 m205 := by
    apply h204.recorded
    change event c.base 204 ((m204.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p204_2]; rfl
  have p205_14 : m205.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m205,m204,m203,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p205_15 : m205.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [m205,m204,m203,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok205 : c.writable (x+32) := (.inr fit205)
  let m206 := storeAdvanced p c.base 205 m205 (x+32) (v)
  obtain ⟨h205,l206⟩ := l205.store (j:=206) (ptr:=x) (a:=x+32) (word:=v) e
    (.Regidx 15) (.Regidx 14) 32 rfl ok205 (e.writeAligned _ ok205) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p205_14)) (reg15 _ _ ((prepare_read (by decide)).trans p205_15)) rfl
  have r205 : Recorded c (event c.base 205 (some (x+32,8))) m205 m206 := by
    apply h205.recorded
    change event c.base 205 ((m205.regs.get? .x14).map fun a => (a+32#64,8)) = _
    rw [p205_14]; rfl
  have fr203 : Same c p s m203 := Same.advance h.frame c.base 202 .x15 (y)
  have fr204 : Same c p s m204 := store_frame e fr203 ok203
  have fr205 : Same c p s m205 := Same.advance fr204 c.base 204 .x15 (v)
  have fr206 : Same c p s m206 := store_frame e fr205 ok205
  have mem : view p m206 = (((view p t).write64 (x+24) (y)).write64 (x+32) (v)) := by
    simp only [m206,m205,m204,m203,m202,kept_view,store_view e]
  have saved : Slots c s (view p m206) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit205 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit203 y hx))))]
  refine ⟨m206,(r202 (r203 (r204 (r205 (.done _))))),⟨⟨l206.stable,fr206,saved⟩,l206.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m206,m205,m204,m203,m202,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem setTime (e : Boundary c p s)
    (h : At c p s t (c.base+824))
    (in4 : t.regs.get? .x14 = some (x))
    (fit207 : c.a.readWord (c.a.now))
    (val196 : (view p t).read64 (c.a.now) = c.a.q.now)
    (fit208 : c.a.editWord (x+40)) :
    ∃ u, Segment c.base c.caller t (setTimeEvents c x) u ∧ At c p s u (c.base+836) ∧
      (view p u) = ((view p t).write64 (x+40) (c.a.q.now)) ∧
      u.regs.get? .x14 = some (x) := by
  let m206 := t
  have l206 : Live c p s m206 206 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p206_2 : m206.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok206 : c.access (c.frame+40) 8 := ⟨rfl,(.inl ⟨40,by decide,by decide,by decide,rfl⟩)⟩
  have value206 : loadWord p m206 (c.frame+40) = c.a.now := by
    rw [readView]
    simp only [m206,kept_view,store_view e]
    exact h.saved.output
  let m207 := advanceRegister c.base 206 m206 .x11 (c.a.now)
  obtain ⟨h206,l207⟩ := l206.load (j:=207) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 11) 40 .x11 id rfl ok206 (e.readAligned _ _ ok206) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p206_2)) value206 put11 rfl (by decide) rfl
  have r206 : Recorded c (event c.base 206 (some (c.frame+40,8))) m206 m207 := by
    apply h206.recorded
    change event c.base 206 ((m206.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p206_2]; rfl
  have p207_11 : m207.regs.get? .x11 = some (c.a.now) := by
    simp (disch := decide) only [m207,m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok207 : c.access (c.a.now) 8 := ⟨rfl,(.inr fit207)⟩
  have value207 : loadWord p m207 (c.a.now) = c.a.q.now := by
    rw [readView]
    simp only [m207,m206,kept_view,store_view e]
    exact val196
  let m208 := advanceRegister c.base 207 m207 .x15 (c.a.q.now)
  obtain ⟨h207,l208⟩ := l207.load (j:=208) (ptr:=c.a.now) (a:=c.a.now) (word:=c.a.q.now) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok207 (e.readAligned _ _ ok207) (by change c.a.now + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p207_11)) value207 put15 rfl (by decide) rfl
  have r207 : Recorded c (event c.base 207 (some (c.a.now,8))) m207 m208 := by
    apply h207.recorded
    change event c.base 207 ((m207.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p207_11]; simp
  have p208_14 : m208.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m208,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p208_15 : m208.regs.get? .x15 = some (c.a.q.now) := by
    simp (disch := decide) only [m208,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok208 : c.writable (x+40) := (.inr fit208)
  let m209 := storeAdvanced p c.base 208 m208 (x+40) (c.a.q.now)
  obtain ⟨h208,l209⟩ := l208.store (j:=209) (ptr:=x) (a:=x+40) (word:=c.a.q.now) e
    (.Regidx 15) (.Regidx 14) 40 rfl ok208 (e.writeAligned _ ok208) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p208_14)) (reg15 _ _ ((prepare_read (by decide)).trans p208_15)) rfl
  have r208 : Recorded c (event c.base 208 (some (x+40,8))) m208 m209 := by
    apply h208.recorded
    change event c.base 208 ((m208.regs.get? .x14).map fun a => (a+40#64,8)) = _
    rw [p208_14]; rfl
  have fr207 : Same c p s m207 := Same.advance h.frame c.base 206 .x11 (c.a.now)
  have fr208 : Same c p s m208 := Same.advance fr207 c.base 207 .x15 (c.a.q.now)
  have fr209 : Same c p s m209 := store_frame e fr208 ok208
  have mem : view p m209 = ((view p t).write64 (x+40) (c.a.q.now)) := by
    simp only [m209,m208,m207,m206,kept_view,store_view e]
  have saved : Slots c s (view p m209) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit208 y hx))))]
  refine ⟨m209,(r206 (r207 (r208 (.done _)))),⟨⟨l209.stable,fr209,saved⟩,l209.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m209,m208,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.RpcMsg.RISCV64
