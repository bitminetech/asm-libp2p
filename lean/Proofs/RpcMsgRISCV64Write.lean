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

theorem startAction (e : Boundary c p s)
    (h : At c p s t (c.base+876))
    (val209 : (view p t).read64 (c.frame+480) = x)
    (val210 : (view p t).read64 (c.frame+488) = y)
    (fit221 : c.a.editWord (x))
    (fit223 : c.a.editWord (x+8)) :
    ∃ u, Segment c.base c.caller t (startActionEvents c x) u ∧ At c p s u (c.base+896) ∧
      (view p u) = (((view p t).write64 (x) (y)).write64 (x+8) ((16#64))) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x16 = some (y) := by
  let m219 := t
  have l219 : Live c p s m219 219 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p219_2 : m219.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m219,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok219 : c.access (c.frame+480) 8 := ⟨rfl,(.inl ⟨480,by decide,by decide,by decide,rfl⟩)⟩
  have value219 : loadWord p m219 (c.frame+480) = x := by
    rw [readView]
    simp only [m219,kept_view,store_view e]
    exact val209
  let m220 := advanceRegister c.base 219 m219 .x14 (x)
  obtain ⟨h219,l220⟩ := l219.load (j:=220) (ptr:=c.frame) (a:=c.frame+480) (word:=x) e
    (.Regidx 2) (.Regidx 14) 480 .x14 id rfl ok219 (e.readAligned _ _ ok219) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p219_2)) value219 put14 rfl (by decide) rfl
  have r219 : Recorded c (event c.base 219 (some (c.frame+480,8))) m219 m220 := by
    apply h219.recorded
    change event c.base 219 ((m219.regs.get? .x2).map fun a => (a+480#64,8)) = _
    rw [p219_2]; rfl
  have p220_2 : m220.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m220,m219,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok220 : c.access (c.frame+488) 8 := ⟨rfl,(.inl ⟨488,by decide,by decide,by decide,rfl⟩)⟩
  have value220 : loadWord p m220 (c.frame+488) = y := by
    rw [readView]
    simp only [m220,m219,kept_view,store_view e]
    exact val210
  let m221 := advanceRegister c.base 220 m220 .x16 (y)
  obtain ⟨h220,l221⟩ := l220.load (j:=221) (ptr:=c.frame) (a:=c.frame+488) (word:=y) e
    (.Regidx 2) (.Regidx 16) 488 .x16 id rfl ok220 (e.readAligned _ _ ok220) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p220_2)) value220 put16 rfl (by decide) rfl
  have r220 : Recorded c (event c.base 220 (some (c.frame+488,8))) m220 m221 := by
    apply h220.recorded
    change event c.base 220 ((m220.regs.get? .x2).map fun a => (a+488#64,8)) = _
    rw [p220_2]; rfl
  have p221_14 : m221.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m221,m220,m219,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p221_16 : m221.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m221,m220,m219,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok221 : c.writable (x) := (.inr fit221)
  let m222 := storeAdvanced p c.base 221 m221 (x) (y)
  obtain ⟨h221,l222⟩ := l221.store (j:=222) (ptr:=x) (a:=x) (word:=y) e
    (.Regidx 16) (.Regidx 14) 0 rfl ok221 (e.writeAligned _ ok221) (by change x + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p221_14)) (reg16 _ _ ((prepare_read (by decide)).trans p221_16)) rfl
  have r221 : Recorded c (event c.base 221 (some (x,8))) m221 m222 := by
    apply h221.recorded
    change event c.base 221 ((m221.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p221_14]; simp
  have ex222 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 222 m222) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 16
    rfl (put15 _ _)
  let m223 := advanceRegister c.base 222 m222 .x15 ((16#64))
  obtain ⟨h222,l223⟩ := l222.writeReg (j:=223) e .x15 ((16#64)) rfl (by decide) rfl ex222
  have r222 : Recorded c (event c.base 222) m222 m223 := h222.recorded rfl
  have p223_14 : m223.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m223,m222,m221,m220,m219,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p223_15 : m223.regs.get? .x15 = some ((16#64)) := by
    simp (disch := decide) only [m223,m222,m221,m220,m219,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok223 : c.writable (x+8) := (.inr fit223)
  let m224 := storeAdvanced p c.base 223 m223 (x+8) ((16#64))
  obtain ⟨h223,l224⟩ := l223.store (j:=224) (ptr:=x) (a:=x+8) (word:=(16#64)) e
    (.Regidx 15) (.Regidx 14) 8 rfl ok223 (e.writeAligned _ ok223) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p223_14)) (reg15 _ _ ((prepare_read (by decide)).trans p223_15)) rfl
  have r223 : Recorded c (event c.base 223 (some (x+8,8))) m223 m224 := by
    apply h223.recorded
    change event c.base 223 ((m223.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p223_14]; rfl
  have fr220 : Same c p s m220 := Same.advance h.frame c.base 219 .x14 (x)
  have fr221 : Same c p s m221 := Same.advance fr220 c.base 220 .x16 (y)
  have fr222 : Same c p s m222 := store_frame e fr221 ok221
  have fr223 : Same c p s m223 := Same.advance fr222 c.base 222 .x15 ((16#64))
  have fr224 : Same c p s m224 := store_frame e fr223 ok223
  have mem : view p m224 = (((view p t).write64 (x) (y)).write64 (x+8) ((16#64))) := by
    simp only [m224,m223,m222,m221,m220,m219,kept_view,store_view e]
  have saved : Slots c s (view p m224) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit223 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit221 y hx))))]
  refine ⟨m224,(r219 (r220 (r221 (r222 (r223 (.done _)))))),⟨⟨l224.stable,fr224,saved⟩,l224.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m224,m223,m222,m221,m220,m219,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem giveHandles (e : Boundary c p s)
    (h : At c p s t (c.base+896))
    (in4 : t.regs.get? .x14 = some (x))
    (in6 : t.regs.get? .x16 = some (y))
    (val214 : (view p t).read64 (c.frame+104) = v)
    (fit225 : c.a.editWord (x+16))
    (val216 : (view p t).read64 (c.frame+48) = handle c.a.q)
    (fit227 : c.a.editWord (x+24)) :
    ∃ u, Segment c.base c.caller t (giveHandlesEvents c x) u ∧ At c p s u (c.base+912) ∧
      (view p u) = (((view p t).write64 (x+16) (v)).write64 (x+24) (handle c.a.q)) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x16 = some (y) := by
  let m224 := t
  have l224 : Live c p s m224 224 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p224_2 : m224.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok224 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value224 : loadWord p m224 (c.frame+104) = v := by
    rw [readView]
    simp only [m224,kept_view,store_view e]
    exact val214
  let m225 := advanceRegister c.base 224 m224 .x15 (v)
  obtain ⟨h224,l225⟩ := l224.load (j:=225) (ptr:=c.frame) (a:=c.frame+104) (word:=v) e
    (.Regidx 2) (.Regidx 15) 104 .x15 id rfl ok224 (e.readAligned _ _ ok224) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p224_2)) value224 put15 rfl (by decide) rfl
  have r224 : Recorded c (event c.base 224 (some (c.frame+104,8))) m224 m225 := by
    apply h224.recorded
    change event c.base 224 ((m224.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p224_2]; rfl
  have p225_14 : m225.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p225_15 : m225.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok225 : c.writable (x+16) := (.inr fit225)
  let m226 := storeAdvanced p c.base 225 m225 (x+16) (v)
  obtain ⟨h225,l226⟩ := l225.store (j:=226) (ptr:=x) (a:=x+16) (word:=v) e
    (.Regidx 15) (.Regidx 14) 16 rfl ok225 (e.writeAligned _ ok225) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p225_14)) (reg15 _ _ ((prepare_read (by decide)).trans p225_15)) rfl
  have r225 : Recorded c (event c.base 225 (some (x+16,8))) m225 m226 := by
    apply h225.recorded
    change event c.base 225 ((m225.regs.get? .x14).map fun a => (a+16#64,8)) = _
    rw [p225_14]; rfl
  have p226_2 : m226.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok226 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value226 : loadWord p m226 (c.frame+48) = handle c.a.q := by
    rw [readView]
    simp only [m226,m225,m224,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+48) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit225 y hx))))]
    exact val216
  let m227 := advanceRegister c.base 226 m226 .x15 (handle c.a.q)
  obtain ⟨h226,l227⟩ := l226.load (j:=227) (ptr:=c.frame) (a:=c.frame+48) (word:=handle c.a.q) e
    (.Regidx 2) (.Regidx 15) 48 .x15 id rfl ok226 (e.readAligned _ _ ok226) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p226_2)) value226 put15 rfl (by decide) rfl
  have r226 : Recorded c (event c.base 226 (some (c.frame+48,8))) m226 m227 := by
    apply h226.recorded
    change event c.base 226 ((m226.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p226_2]; rfl
  have p227_14 : m227.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p227_15 : m227.regs.get? .x15 = some (handle c.a.q) := by
    simp (disch := decide) only [m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok227 : c.writable (x+24) := (.inr fit227)
  let m228 := storeAdvanced p c.base 227 m227 (x+24) (handle c.a.q)
  obtain ⟨h227,l228⟩ := l227.store (j:=228) (ptr:=x) (a:=x+24) (word:=handle c.a.q) e
    (.Regidx 15) (.Regidx 14) 24 rfl ok227 (e.writeAligned _ ok227) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p227_14)) (reg15 _ _ ((prepare_read (by decide)).trans p227_15)) rfl
  have r227 : Recorded c (event c.base 227 (some (x+24,8))) m227 m228 := by
    apply h227.recorded
    change event c.base 227 ((m227.regs.get? .x14).map fun a => (a+24#64,8)) = _
    rw [p227_14]; rfl
  have fr225 : Same c p s m225 := Same.advance h.frame c.base 224 .x15 (v)
  have fr226 : Same c p s m226 := store_frame e fr225 ok225
  have fr227 : Same c p s m227 := Same.advance fr226 c.base 226 .x15 (handle c.a.q)
  have fr228 : Same c p s m228 := store_frame e fr227 ok227
  have mem : view p m228 = (((view p t).write64 (x+16) (v)).write64 (x+24) (handle c.a.q)) := by
    simp only [m228,m227,m226,m225,m224,kept_view,store_view e]
  have saved : Slots c s (view p m228) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit227 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit225 y hx))))]
  refine ⟨m228,(r224 (r225 (r226 (r227 (.done _))))),⟨⟨l228.stable,fr228,saved⟩,l228.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m228,m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]


theorem giveBody (e : Boundary c p s) (off len n : Word)
    (h : At c p s t (c.base+912))
    (in4 : t.regs.get? .x14 = some (x))
    (in6 : t.regs.get? .x16 = some (y))
    (val218 : (view p t).read64 (c.frame+472) = off)
    (fit229 : c.a.editWord (x+32))
    (val220 : (view p t).read64 (c.frame+80) = len)
    (fit231 : c.a.editWord (x+40))
    (val222 : (view p t).read64 (c.frame+128) = n)
    (fit233 : c.a.editWord (x+48)) :
    ∃ u, Segment c.base c.caller t (giveBodyEvents c x) u ∧ At c p s u (c.base+936) ∧
      (view p u) = ((((view p t).write64 (x+32) (off)).write64 (x+40) (len)).write64 (x+48) (n)) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x16 = some (y) := by
  let m228 := t
  have l228 : Live c p s m228 228 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p228_2 : m228.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok228 : c.access (c.frame+472) 8 := ⟨rfl,(.inl ⟨472,by decide,by decide,by decide,rfl⟩)⟩
  have value228 : loadWord p m228 (c.frame+472) = off := by
    rw [readView]
    simp only [m228,kept_view,store_view e]
    exact val218
  let m229 := advanceRegister c.base 228 m228 .x15 (off)
  obtain ⟨h228,l229⟩ := l228.load (j:=229) (ptr:=c.frame) (a:=c.frame+472) (word:=off) e
    (.Regidx 2) (.Regidx 15) 472 .x15 id rfl ok228 (e.readAligned _ _ ok228) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p228_2)) value228 put15 rfl (by decide) rfl
  have r228 : Recorded c (event c.base 228 (some (c.frame+472,8))) m228 m229 := by
    apply h228.recorded
    change event c.base 228 ((m228.regs.get? .x2).map fun a => (a+472#64,8)) = _
    rw [p228_2]; rfl
  have p229_14 : m229.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p229_15 : m229.regs.get? .x15 = some (off) := by
    simp (disch := decide) only [m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok229 : c.writable (x+32) := (.inr fit229)
  let m230 := storeAdvanced p c.base 229 m229 (x+32) (off)
  obtain ⟨h229,l230⟩ := l229.store (j:=230) (ptr:=x) (a:=x+32) (word:=off) e
    (.Regidx 15) (.Regidx 14) 32 rfl ok229 (e.writeAligned _ ok229) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p229_14)) (reg15 _ _ ((prepare_read (by decide)).trans p229_15)) rfl
  have r229 : Recorded c (event c.base 229 (some (x+32,8))) m229 m230 := by
    apply h229.recorded
    change event c.base 229 ((m229.regs.get? .x14).map fun a => (a+32#64,8)) = _
    rw [p229_14]; rfl
  have p230_2 : m230.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok230 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value230 : loadWord p m230 (c.frame+80) = len := by
    rw [readView]
    simp only [m230,m229,m228,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit229 y hx))))]
    exact val220
  let m231 := advanceRegister c.base 230 m230 .x15 (len)
  obtain ⟨h230,l231⟩ := l230.load (j:=231) (ptr:=c.frame) (a:=c.frame+80) (word:=len) e
    (.Regidx 2) (.Regidx 15) 80 .x15 id rfl ok230 (e.readAligned _ _ ok230) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p230_2)) value230 put15 rfl (by decide) rfl
  have r230 : Recorded c (event c.base 230 (some (c.frame+80,8))) m230 m231 := by
    apply h230.recorded
    change event c.base 230 ((m230.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p230_2]; rfl
  have p231_14 : m231.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m231,m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p231_15 : m231.regs.get? .x15 = some (len) := by
    simp (disch := decide) only [m231,m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok231 : c.writable (x+40) := (.inr fit231)
  let m232 := storeAdvanced p c.base 231 m231 (x+40) (len)
  obtain ⟨h231,l232⟩ := l231.store (j:=232) (ptr:=x) (a:=x+40) (word:=len) e
    (.Regidx 15) (.Regidx 14) 40 rfl ok231 (e.writeAligned _ ok231) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p231_14)) (reg15 _ _ ((prepare_read (by decide)).trans p231_15)) rfl
  have r231 : Recorded c (event c.base 231 (some (x+40,8))) m231 m232 := by
    apply h231.recorded
    change event c.base 231 ((m231.regs.get? .x14).map fun a => (a+40#64,8)) = _
    rw [p231_14]; rfl
  have p232_2 : m232.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m232,m231,m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok232 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value232 : loadWord p m232 (c.frame+128) = n := by
    rw [readView]
    simp only [m232,m231,m230,m229,m228,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit231 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit229 y hx))))]
    exact val222
  let m233 := advanceRegister c.base 232 m232 .x15 (n)
  obtain ⟨h232,l233⟩ := l232.load (j:=233) (ptr:=c.frame) (a:=c.frame+128) (word:=n) e
    (.Regidx 2) (.Regidx 15) 128 .x15 id rfl ok232 (e.readAligned _ _ ok232) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p232_2)) value232 put15 rfl (by decide) rfl
  have r232 : Recorded c (event c.base 232 (some (c.frame+128,8))) m232 m233 := by
    apply h232.recorded
    change event c.base 232 ((m232.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p232_2]; rfl
  have p233_14 : m233.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m233,m232,m231,m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p233_15 : m233.regs.get? .x15 = some (n) := by
    simp (disch := decide) only [m233,m232,m231,m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok233 : c.writable (x+48) := (.inr fit233)
  let m234 := storeAdvanced p c.base 233 m233 (x+48) (n)
  obtain ⟨h233,l234⟩ := l233.store (j:=234) (ptr:=x) (a:=x+48) (word:=n) e
    (.Regidx 15) (.Regidx 14) 48 rfl ok233 (e.writeAligned _ ok233) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p233_14)) (reg15 _ _ ((prepare_read (by decide)).trans p233_15)) rfl
  have r233 : Recorded c (event c.base 233 (some (x+48,8))) m233 m234 := by
    apply h233.recorded
    change event c.base 233 ((m233.regs.get? .x14).map fun a => (a+48#64,8)) = _
    rw [p233_14]; rfl
  have fr229 : Same c p s m229 := Same.advance h.frame c.base 228 .x15 (off)
  have fr230 : Same c p s m230 := store_frame e fr229 ok229
  have fr231 : Same c p s m231 := Same.advance fr230 c.base 230 .x15 (len)
  have fr232 : Same c p s m232 := store_frame e fr231 ok231
  have fr233 : Same c p s m233 := Same.advance fr232 c.base 232 .x15 (n)
  have fr234 : Same c p s m234 := store_frame e fr233 ok233
  have mem : view p m234 = ((((view p t).write64 (x+32) (off)).write64 (x+40) (len)).write64 (x+48) (n)) := by
    simp only [m234,m233,m232,m231,m230,m229,m228,kept_view,store_view e]
  have saved : Slots c s (view p m234) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit233 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit231 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit229 y hx))))]
  refine ⟨m234,(r228 (r229 (r230 (r231 (r232 (r233 (.done _))))))),⟨⟨l234.stable,fr234,saved⟩,l234.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m234,m233,m232,m231,m230,m229,m228,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]


end Libp2p.RpcMsg.RISCV64
