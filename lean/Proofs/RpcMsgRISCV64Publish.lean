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

theorem padding (e : Boundary c p s)
    (h : At c p s t (c.base+936))
    (in4 : t.regs.get? .x14 = some (x))
    (in6 : t.regs.get? .x16 = some (y))
    (fit237 : c.a.editWord (((y + x) - 8))) :
    ∃ u, Segment c.base c.caller t (paddingEvents c x y) u ∧ At c p s u (c.base+952) ∧
      (view p u) = ((view p t).write64 (((y + x) - 8)) ((0#64))) ∧
      u.regs.get? .x14 = some (x) := by
  let m234 := t
  have l234 : Live c p s m234 234 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p234_16 : m234.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m234,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p234_14 : m234.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m234,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ex234 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 234 m234) _ (.Regidx 16) (.Regidx 14) (.Regidx 16) .ADD (y) (x)
    (reg16 _ _ ((prepare_read (by decide)).trans p234_16)) (reg14 _ _ ((prepare_read (by decide)).trans p234_14)) (put16 _ _)
  let m235 := advanceRegister c.base 234 m234 .x16 ((y + x))
  obtain ⟨h234,l235⟩ := l234.writeReg (j:=235) e .x16 ((y + x)) rfl (by decide) rfl ex234
  have r234 : Recorded c (event c.base 234) m234 m235 := h234.recorded rfl
  have ex235 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 235 m235) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 0
    rfl (put15 _ _)
  have same235 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same235] at ex235
  let m236 := advanceRegister c.base 235 m235 .x15 ((0#64))
  obtain ⟨h235,l236⟩ := l235.writeReg (j:=236) e .x15 ((0#64)) rfl (by decide) rfl ex235
  have r235 : Recorded c (event c.base 235) m235 m236 := h235.recorded rfl
  have p236_16 : m236.regs.get? .x16 = some ((y + x)) := by
    simp (disch := decide) only [m236,m235,m234,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ex236 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 236 m236) _ (.Regidx 16) (.Regidx 16) .ADDI ((y + x)) 4088
    (reg16 _ _ ((prepare_read (by decide)).trans p236_16)) (put16 _ _)
  have subEight (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4088 = a - 8 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subEight] at ex236
  let m237 := advanceRegister c.base 236 m236 .x16 (((y + x) - 8))
  obtain ⟨h236,l237⟩ := l236.writeReg (j:=237) e .x16 (((y + x) - 8)) rfl (by decide) rfl ex236
  have r236 : Recorded c (event c.base 236) m236 m237 := h236.recorded rfl
  have p237_16 : m237.regs.get? .x16 = some (((y + x) - 8)) := by
    simp (disch := decide) only [m237,m236,m235,m234,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p237_15 : m237.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m237,m236,m235,m234,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok237 : c.writable (((y + x) - 8)) := (.inr fit237)
  let m238 := storeAdvanced p c.base 237 m237 (((y + x) - 8)) ((0#64))
  obtain ⟨h237,l238⟩ := l237.store (j:=238) (ptr:=((y + x) - 8)) (a:=((y + x) - 8)) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 16) 0 rfl ok237 (e.writeAligned _ ok237) (by change ((y + x) - 8) + 0#64 = _; simp)
    (reg16 _ _ ((prepare_read (by decide)).trans p237_16)) (reg15 _ _ ((prepare_read (by decide)).trans p237_15)) rfl
  have r237 : Recorded c (event c.base 237 (some (((y + x) - 8),8))) m237 m238 := by
    apply h237.recorded
    change event c.base 237 ((m237.regs.get? .x16).map fun a => (a+0#64,8)) = _
    rw [p237_16]; simp
  have fr235 : Same c p s m235 := Same.advance h.frame c.base 234 .x16 ((y + x))
  have fr236 : Same c p s m236 := Same.advance fr235 c.base 235 .x15 ((0#64))
  have fr237 : Same c p s m237 := Same.advance fr236 c.base 236 .x16 (((y + x) - 8))
  have fr238 : Same c p s m238 := store_frame e fr237 ok237
  have mem : view p m238 = ((view p t).write64 (((y + x) - 8)) ((0#64))) := by
    simp only [m238,m237,m236,m235,m234,kept_view,store_view e]
  have saved : Slots c s (view p m238) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=((y + x) - 8)) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit237 y hx))))]
  refine ⟨m238,(r234 (r235 (r236 (r237 (.done _))))),⟨⟨l238.stable,fr238,saved⟩,l238.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m238,m237,m236,m235,m234,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]


theorem nameStart (e : Boundary c p s)
    (h : At c p s t (c.base+952))
    (in4 : t.regs.get? .x14 = some (x))
    (val231 : (view p t).read64 (c.frame+128) = y) :
    ∃ u, Segment c.base c.caller t (nameStartEvents c) u ∧ At c p s u (c.base+968) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.frame+208) ∧
      u.regs.get? .x15 = some ((x + 56)) ∧
      u.regs.get? .x16 = some (y) := by
  let m238 := t
  have l238 : Live c p s m238 238 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p238_14 : m238.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m238,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex238 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 238 m238) _ (.Regidx 14) (.Regidx 15) .ADDI (x) 0
    (reg14 _ _ ((prepare_read (by decide)).trans p238_14)) (put15 _ _)
  have same238 : BehaviourPenalty.RISCV64.immediateResult .ADDI (x) 0 = x := by
    change x + 0#64 = _
    simp
  rw [same238] at ex238
  let m239 := advanceRegister c.base 238 m238 .x15 (x)
  obtain ⟨h238,l239⟩ := l238.writeReg (j:=239) e .x15 (x) rfl (by decide) rfl ex238
  have r238 : Recorded c (event c.base 238) m238 m239 := h238.recorded rfl
  have p239_15 : m239.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m239,m238,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex239 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 239 m239) _ (.Regidx 15) (.Regidx 15) .ADDI (x) 56
    (reg15 _ _ ((prepare_read (by decide)).trans p239_15)) (put15 _ _)
  let m240 := advanceRegister c.base 239 m239 .x15 ((x + 56))
  obtain ⟨h239,l240⟩ := l239.writeReg (j:=240) e .x15 ((x + 56)) rfl (by decide) rfl ex239
  have r239 : Recorded c (event c.base 239) m239 m240 := h239.recorded rfl
  have p240_2 : m240.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex240 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 240 m240) _ (.Regidx 2) (.Regidx 14) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p240_2)) (put14 _ _)
  let m241 := advanceRegister c.base 240 m240 .x14 (c.frame+208)
  obtain ⟨h240,l241⟩ := l240.writeReg (j:=241) e .x14 (c.frame+208) rfl (by decide) rfl ex240
  have r240 : Recorded c (event c.base 240) m240 m241 := h240.recorded rfl
  have p241_2 : m241.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok241 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value241 : loadWord p m241 (c.frame+128) = y := by
    rw [readView]
    simp only [m241,m240,m239,m238,kept_view,store_view e]
    exact val231
  let m242 := advanceRegister c.base 241 m241 .x16 (y)
  obtain ⟨h241,l242⟩ := l241.load (j:=242) (ptr:=c.frame) (a:=c.frame+128) (word:=y) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok241 (e.readAligned _ _ ok241) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p241_2)) value241 put16 rfl (by decide) rfl
  have r241 : Recorded c (event c.base 241 (some (c.frame+128,8))) m241 m242 := by
    apply h241.recorded
    change event c.base 241 ((m241.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p241_2]; rfl
  have fr239 : Same c p s m239 := Same.advance h.frame c.base 238 .x15 (x)
  have fr240 : Same c p s m240 := Same.advance fr239 c.base 239 .x15 ((x + 56))
  have fr241 : Same c p s m241 := Same.advance fr240 c.base 240 .x14 (c.frame+208)
  have fr242 : Same c p s m242 := Same.advance fr241 c.base 241 .x16 (y)
  have mem : view p m242 = (view p t) := by
    simp only [m242,m241,m240,m239,m238,kept_view,store_view e]
  have saved : Slots c s (view p m242) := by
    simp only [mem]
    exact h.saved
  refine ⟨m242,(r238 (r239 (r240 (r241 (.done _))))),⟨⟨l242.stable,fr242,saved⟩,l242.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m242,m241,m240,m239,m238,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.RpcMsg.RISCV64
