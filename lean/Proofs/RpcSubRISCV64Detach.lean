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

theorem meshBit (e : Boundary c p s)
    (h : At c p s t (c.base+760))
    (val194 : (view p t).read64 (c.frame+96) = x)
    (fit191 : c.a.readWord (x))
    (val195 : (view p t).read64 (x) = y) :
    ∃ u, Segment c.base c.caller t (meshBitEvents c x) u ∧ At c p s u (c.base+772) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (x) ∧
      u.regs.get? .x16 = some ((y &&& 2)) := by
  let m190 := t
  have l190 : Live c p s m190 190 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p190_2 : m190.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok190 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value190 : loadWord p m190 (c.frame+96) = x := by
    rw [readView]
    simp only [m190,kept_view,store_view e]
    exact val194
  let m191 := advanceRegister c.base 190 m190 .x10 (x)
  obtain ⟨h190,l191⟩ := l190.load (j:=191) (ptr:=c.frame) (a:=c.frame+96) (word:=x) e
    (.Regidx 2) (.Regidx 10) 96 .x10 id rfl ok190 (e.readAligned _ _ ok190) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p190_2)) value190 put10 rfl (by decide) rfl
  have r190 : Recorded c (event c.base 190 (some (c.frame+96,8))) m190 m191 := by
    apply h190.recorded
    change event c.base 190 ((m190.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p190_2]; rfl
  have p191_10 : m191.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok191 : c.access (x) 8 := ⟨rfl,(.inr fit191)⟩
  have value191 : loadWord p m191 (x) = y := by
    rw [readView]
    simp only [m191,m190,kept_view,store_view e]
    exact val195
  let m192 := advanceRegister c.base 191 m191 .x16 (y)
  obtain ⟨h191,l192⟩ := l191.load (j:=192) (ptr:=x) (a:=x) (word:=y) e
    (.Regidx 10) (.Regidx 16) 0 .x16 id rfl ok191 (e.readAligned _ _ ok191) (by change x + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p191_10)) value191 put16 rfl (by decide) rfl
  have r191 : Recorded c (event c.base 191 (some (x,8))) m191 m192 := by
    apply h191.recorded
    change event c.base 191 ((m191.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p191_10]; simp
  have p192_16 : m192.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex192 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 192 m192) _ (.Regidx 16) (.Regidx 16) .ANDI (y) 2
    (reg16 _ _ ((prepare_read (by decide)).trans p192_16)) (put16 _ _)
  let m193 := advanceRegister c.base 192 m192 .x16 ((y &&& 2))
  obtain ⟨h192,l193⟩ := l192.writeReg (j:=193) e .x16 ((y &&& 2)) rfl (by decide) rfl ex192
  have r192 : Recorded c (event c.base 192) m192 m193 := h192.recorded rfl
  have fr191 : Same c p s m191 := Same.advance h.frame c.base 190 .x10 (x)
  have fr192 : Same c p s m192 := Same.advance fr191 c.base 191 .x16 (y)
  have fr193 : Same c p s m193 := Same.advance fr192 c.base 192 .x16 ((y &&& 2))
  have mem : view p m193 = (view p t) := by
    simp only [m193,m192,m191,m190,kept_view,store_view e]
  have saved : Slots c s (view p m193) := by
    simp only [mem]
    exact h.saved
  refine ⟨m193,(r190 (r191 (r192 (.done _)))),⟨⟨l193.stable,fr193,saved⟩,l193.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m193,m192,m191,m190,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem removeArgs (e : Boundary c p s)
    (h : At c p s t (c.base+776))
    (in0 : t.regs.get? .x10 = some (y))
    (val198 : (view p t).read64 (c.frame+104) = x) :
    ∃ u, Segment c.base c.caller t (removeArgsEvents c) u ∧ At c p s u (c.base+792) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (y) ∧
      u.regs.get? .x11 = some (x) ∧
      u.regs.get? .x12 = some (c.a.now) ∧
      u.regs.get? .x13 = some ((c.a.state + 920)) := by
  let m194 := t
  have l194 : Live c p s m194 194 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p194_2 : m194.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok194 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value194 : loadWord p m194 (c.frame+104) = x := by
    rw [readView]
    simp only [m194,kept_view,store_view e]
    exact val198
  let m195 := advanceRegister c.base 194 m194 .x11 (x)
  obtain ⟨h194,l195⟩ := l194.load (j:=195) (ptr:=c.frame) (a:=c.frame+104) (word:=x) e
    (.Regidx 2) (.Regidx 11) 104 .x11 id rfl ok194 (e.readAligned _ _ ok194) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p194_2)) value194 put11 rfl (by decide) rfl
  have r194 : Recorded c (event c.base 194 (some (c.frame+104,8))) m194 m195 := by
    apply h194.recorded
    change event c.base 194 ((m194.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p194_2]; rfl
  have p195_2 : m195.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok195 : c.access (c.frame+40) 8 := ⟨rfl,(.inl ⟨40,by decide,by decide,by decide,rfl⟩)⟩
  have value195 : loadWord p m195 (c.frame+40) = c.a.now := by
    rw [readView]
    simp only [m195,m194,kept_view,store_view e]
    exact h.saved.output
  let m196 := advanceRegister c.base 195 m195 .x12 (c.a.now)
  obtain ⟨h195,l196⟩ := l195.load (j:=196) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 12) 40 .x12 id rfl ok195 (e.readAligned _ _ ok195) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p195_2)) value195 put12 rfl (by decide) rfl
  have r195 : Recorded c (event c.base 195 (some (c.frame+40,8))) m195 m196 := by
    apply h195.recorded
    change event c.base 195 ((m195.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p195_2]; rfl
  have p196_2 : m196.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m196,m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok196 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value196 : loadWord p m196 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m196,m195,m194,kept_view,store_view e]
    exact h.saved.state
  let m197 := advanceRegister c.base 196 m196 .x13 (c.a.state)
  obtain ⟨h196,l197⟩ := l196.load (j:=197) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 13) 16 .x13 id rfl ok196 (e.readAligned _ _ ok196) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p196_2)) value196 put13 rfl (by decide) rfl
  have r196 : Recorded c (event c.base 196 (some (c.frame+16,8))) m196 m197 := by
    apply h196.recorded
    change event c.base 196 ((m196.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p196_2]; rfl
  have p197_13 : m197.regs.get? .x13 = some (c.a.state) := by
    simp (disch := decide) only [m197,m196,m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex197 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 197 m197) _ (.Regidx 13) (.Regidx 13) .ADDI (c.a.state) 920
    (reg13 _ _ ((prepare_read (by decide)).trans p197_13)) (put13 _ _)
  let m198 := advanceRegister c.base 197 m197 .x13 ((c.a.state + 920))
  obtain ⟨h197,l198⟩ := l197.writeReg (j:=198) e .x13 ((c.a.state + 920)) rfl (by decide) rfl ex197
  have r197 : Recorded c (event c.base 197) m197 m198 := h197.recorded rfl
  have fr195 : Same c p s m195 := Same.advance h.frame c.base 194 .x11 (x)
  have fr196 : Same c p s m196 := Same.advance fr195 c.base 195 .x12 (c.a.now)
  have fr197 : Same c p s m197 := Same.advance fr196 c.base 196 .x13 (c.a.state)
  have fr198 : Same c p s m198 := Same.advance fr197 c.base 197 .x13 ((c.a.state + 920))
  have mem : view p m198 = (view p t) := by
    simp only [m198,m197,m196,m195,m194,kept_view,store_view e]
  have saved : Slots c s (view p m198) := by
    simp only [mem]
    exact h.saved
  refine ⟨m198,(r194 (r195 (r196 (r197 (.done _))))),⟨⟨l198.stable,fr198,saved⟩,l198.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m198,m197,m196,m195,m194,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem dropFanout (e : Boundary c p s) (flags fanout : Word)
    (h : At c p s t (c.base+840))
    (val204 : (view p t).read64 (c.frame+96) = x)
    (val205 : (view p t).read64 (c.frame+104) = y)
    (fit212 : c.a.readWord (x))
    (val206 : (view p t).read64 (x) = flags)
    (fit216 : c.a.readWord (y+296))
    (val210 : (view p t).read64 (y+296) = fanout)
    (fit218 : c.a.editWord (y+296))
    (fit220 : c.a.editWord (x)) :
    ∃ u, Segment c.base c.caller t (dropFanoutEvents c x y) u ∧ At c p s u (c.base+884) ∧
      (view p u) = (((view p t).write64 (y+296) ((fanout - ((flags >>> 2) &&& 1)))).write64 (x) ((flags &&& (-32)))) ∧
      u.regs.get? .x11 = some (y) ∧
      u.regs.get? .x16 = some ((fanout - ((flags >>> 2) &&& 1))) := by
  let m210 := t
  have l210 : Live c p s m210 210 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p210_2 : m210.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok210 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value210 : loadWord p m210 (c.frame+96) = x := by
    rw [readView]
    simp only [m210,kept_view,store_view e]
    exact val204
  let m211 := advanceRegister c.base 210 m210 .x10 (x)
  obtain ⟨h210,l211⟩ := l210.load (j:=211) (ptr:=c.frame) (a:=c.frame+96) (word:=x) e
    (.Regidx 2) (.Regidx 10) 96 .x10 id rfl ok210 (e.readAligned _ _ ok210) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p210_2)) value210 put10 rfl (by decide) rfl
  have r210 : Recorded c (event c.base 210 (some (c.frame+96,8))) m210 m211 := by
    apply h210.recorded
    change event c.base 210 ((m210.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p210_2]; rfl
  have p211_2 : m211.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok211 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value211 : loadWord p m211 (c.frame+104) = y := by
    rw [readView]
    simp only [m211,m210,kept_view,store_view e]
    exact val205
  let m212 := advanceRegister c.base 211 m211 .x11 (y)
  obtain ⟨h211,l212⟩ := l211.load (j:=212) (ptr:=c.frame) (a:=c.frame+104) (word:=y) e
    (.Regidx 2) (.Regidx 11) 104 .x11 id rfl ok211 (e.readAligned _ _ ok211) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p211_2)) value211 put11 rfl (by decide) rfl
  have r211 : Recorded c (event c.base 211 (some (c.frame+104,8))) m211 m212 := by
    apply h211.recorded
    change event c.base 211 ((m211.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p211_2]; rfl
  have p212_10 : m212.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok212 : c.access (x) 8 := ⟨rfl,(.inr fit212)⟩
  have value212 : loadWord p m212 (x) = flags := by
    rw [readView]
    simp only [m212,m211,m210,kept_view,store_view e]
    exact val206
  let m213 := advanceRegister c.base 212 m212 .x14 (flags)
  obtain ⟨h212,l213⟩ := l212.load (j:=213) (ptr:=x) (a:=x) (word:=flags) e
    (.Regidx 10) (.Regidx 14) 0 .x14 id rfl ok212 (e.readAligned _ _ ok212) (by change x + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p212_10)) value212 put14 rfl (by decide) rfl
  have r212 : Recorded c (event c.base 212 (some (x,8))) m212 m213 := by
    apply h212.recorded
    change event c.base 212 ((m212.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p212_10]; simp
  have p213_14 : m213.regs.get? .x14 = some (flags) := by
    simp (disch := decide) only [m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex213 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 213 m213) _ (.Regidx 14) (.Regidx 15) .ADDI (flags) 0
    (reg14 _ _ ((prepare_read (by decide)).trans p213_14)) (put15 _ _)
  have same213 : BehaviourPenalty.RISCV64.immediateResult .ADDI (flags) 0 = flags := by
    change flags + 0#64 = _
    simp
  rw [same213] at ex213
  let m214 := advanceRegister c.base 213 m213 .x15 (flags)
  obtain ⟨h213,l214⟩ := l213.writeReg (j:=214) e .x15 (flags) rfl (by decide) rfl ex213
  have r213 : Recorded c (event c.base 213) m213 m214 := h213.recorded rfl
  have p214_15 : m214.regs.get? .x15 = some (flags) := by
    simp (disch := decide) only [m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex214 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 214 m214) _ (.Regidx 15) (.Regidx 15) .SRLI (flags) 2
    (reg15 _ _ ((prepare_read (by decide)).trans p214_15)) (put15 _ _)
  let m215 := advanceRegister c.base 214 m214 .x15 ((flags >>> 2))
  obtain ⟨h214,l215⟩ := l214.writeReg (j:=215) e .x15 ((flags >>> 2)) rfl (by decide) rfl ex214
  have r214 : Recorded c (event c.base 214) m214 m215 := h214.recorded rfl
  have p215_15 : m215.regs.get? .x15 = some ((flags >>> 2)) := by
    simp (disch := decide) only [m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex215 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 215 m215) _ (.Regidx 15) (.Regidx 15) .ANDI ((flags >>> 2)) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p215_15)) (put15 _ _)
  let m216 := advanceRegister c.base 215 m215 .x15 (((flags >>> 2) &&& 1))
  obtain ⟨h215,l216⟩ := l215.writeReg (j:=216) e .x15 (((flags >>> 2) &&& 1)) rfl (by decide) rfl ex215
  have r215 : Recorded c (event c.base 215) m215 m216 := h215.recorded rfl
  have p216_11 : m216.regs.get? .x11 = some (y) := by
    simp (disch := decide) only [m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok216 : c.access (y+296) 8 := ⟨rfl,(.inr fit216)⟩
  have value216 : loadWord p m216 (y+296) = fanout := by
    rw [readView]
    simp only [m216,m215,m214,m213,m212,m211,m210,kept_view,store_view e]
    exact val210
  let m217 := advanceRegister c.base 216 m216 .x16 (fanout)
  obtain ⟨h216,l217⟩ := l216.load (j:=217) (ptr:=y) (a:=y+296) (word:=fanout) e
    (.Regidx 11) (.Regidx 16) 296 .x16 id rfl ok216 (e.readAligned _ _ ok216) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p216_11)) value216 put16 rfl (by decide) rfl
  have r216 : Recorded c (event c.base 216 (some (y+296,8))) m216 m217 := by
    apply h216.recorded
    change event c.base 216 ((m216.regs.get? .x11).map fun a => (a+296#64,8)) = _
    rw [p216_11]; rfl
  have p217_16 : m217.regs.get? .x16 = some (fanout) := by
    simp (disch := decide) only [m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p217_15 : m217.regs.get? .x15 = some (((flags >>> 2) &&& 1)) := by
    simp (disch := decide) only [m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex217 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 217 m217) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB (fanout) (((flags >>> 2) &&& 1))
    (reg16 _ _ ((prepare_read (by decide)).trans p217_16)) (reg15 _ _ ((prepare_read (by decide)).trans p217_15)) (put16 _ _)
  let m218 := advanceRegister c.base 217 m217 .x16 ((fanout - ((flags >>> 2) &&& 1)))
  obtain ⟨h217,l218⟩ := l217.writeReg (j:=218) e .x16 ((fanout - ((flags >>> 2) &&& 1))) rfl (by decide) rfl ex217
  have r217 : Recorded c (event c.base 217) m217 m218 := h217.recorded rfl
  have p218_11 : m218.regs.get? .x11 = some (y) := by
    simp (disch := decide) only [m218,m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p218_16 : m218.regs.get? .x16 = some ((fanout - ((flags >>> 2) &&& 1))) := by
    simp (disch := decide) only [m218,m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok218 : c.writable (y+296) := (.inr fit218)
  let m219 := storeAdvanced p c.base 218 m218 (y+296) ((fanout - ((flags >>> 2) &&& 1)))
  obtain ⟨h218,l219⟩ := l218.store (j:=219) (ptr:=y) (a:=y+296) (word:=(fanout - ((flags >>> 2) &&& 1))) e
    (.Regidx 16) (.Regidx 11) 296 rfl ok218 (e.writeAligned _ ok218) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p218_11)) (reg16 _ _ ((prepare_read (by decide)).trans p218_16)) rfl
  have r218 : Recorded c (event c.base 218 (some (y+296,8))) m218 m219 := by
    apply h218.recorded
    change event c.base 218 ((m218.regs.get? .x11).map fun a => (a+296#64,8)) = _
    rw [p218_11]; rfl
  have p219_14 : m219.regs.get? .x14 = some (flags) := by
    simp (disch := decide) only [m219,m218,m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex219 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 219 m219) _ (.Regidx 14) (.Regidx 14) .ANDI (flags) 4064
    (reg14 _ _ ((prepare_read (by decide)).trans p219_14)) (put14 _ _)
  let m220 := advanceRegister c.base 219 m219 .x14 ((flags &&& (-32)))
  obtain ⟨h219,l220⟩ := l219.writeReg (j:=220) e .x14 ((flags &&& (-32))) rfl (by decide) rfl ex219
  have r219 : Recorded c (event c.base 219) m219 m220 := h219.recorded rfl
  have p220_10 : m220.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [m220,m219,m218,m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p220_14 : m220.regs.get? .x14 = some ((flags &&& (-32))) := by
    simp (disch := decide) only [m220,m219,m218,m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok220 : c.writable (x) := (.inr fit220)
  let m221 := storeAdvanced p c.base 220 m220 (x) ((flags &&& (-32)))
  obtain ⟨h220,l221⟩ := l220.store (j:=221) (ptr:=x) (a:=x) (word:=(flags &&& (-32))) e
    (.Regidx 14) (.Regidx 10) 0 rfl ok220 (e.writeAligned _ ok220) (by change x + 0#64 = _; simp)
    (reg10 _ _ ((prepare_read (by decide)).trans p220_10)) (reg14 _ _ ((prepare_read (by decide)).trans p220_14)) rfl
  have r220 : Recorded c (event c.base 220 (some (x,8))) m220 m221 := by
    apply h220.recorded
    change event c.base 220 ((m220.regs.get? .x10).map fun a => (a+0#64,8)) = _
    rw [p220_10]; simp
  have fr211 : Same c p s m211 := Same.advance h.frame c.base 210 .x10 (x)
  have fr212 : Same c p s m212 := Same.advance fr211 c.base 211 .x11 (y)
  have fr213 : Same c p s m213 := Same.advance fr212 c.base 212 .x14 (flags)
  have fr214 : Same c p s m214 := Same.advance fr213 c.base 213 .x15 (flags)
  have fr215 : Same c p s m215 := Same.advance fr214 c.base 214 .x15 ((flags >>> 2))
  have fr216 : Same c p s m216 := Same.advance fr215 c.base 215 .x15 (((flags >>> 2) &&& 1))
  have fr217 : Same c p s m217 := Same.advance fr216 c.base 216 .x16 (fanout)
  have fr218 : Same c p s m218 := Same.advance fr217 c.base 217 .x16 ((fanout - ((flags >>> 2) &&& 1)))
  have fr219 : Same c p s m219 := store_frame e fr218 ok218
  have fr220 : Same c p s m220 := Same.advance fr219 c.base 219 .x14 ((flags &&& (-32)))
  have fr221 : Same c p s m221 := store_frame e fr220 ok220
  have mem : view p m221 = (((view p t).write64 (y+296) ((fanout - ((flags >>> 2) &&& 1)))).write64 (x) ((flags &&& (-32)))) := by
    simp only [m221,m220,m219,m218,m217,m216,m215,m214,m213,m212,m211,m210,kept_view,store_view e]
  have saved : Slots c s (view p m221) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit220 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=y+296) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit218 y hx))))]
  refine ⟨m221,(r210 (r211 (r212 (r213 (r214 (r215 (r216 (r217 (r218 (r219 (r220 (.done _)))))))))))),⟨⟨l221.stable,fr221,saved⟩,l221.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m221,m220,m219,m218,m217,m216,m215,m214,m213,m212,m211,m210,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcSub.RISCV64
