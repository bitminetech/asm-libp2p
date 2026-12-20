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

theorem dropSubscriber (e : Boundary c p s)
    (h : At c p s t (c.base+884))
    (in1 : t.regs.get? .x11 = some (x))
    (in6 : t.regs.get? .x16 = some (y))
    (fit221 : c.a.readWord (x+312))
    (val215 : (view p t).read64 (x+312) = v)
    (fit223 : c.a.editWord (x+312)) :
    ∃ u, Segment c.base c.caller t (dropSubscriberEvents c x) u ∧ At c p s u (c.base+896) ∧
      (view p u) = ((view p t).write64 (x+312) ((v - 1))) ∧
      u.regs.get? .x11 = some (x) ∧
      u.regs.get? .x15 = some ((v - 1)) ∧
      u.regs.get? .x16 = some (y) := by
  let m221 := t
  have l221 : Live c p s m221 221 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p221_11 : m221.regs.get? .x11 = some (x) := by
    simp (disch := decide) only [m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in6]
  have ok221 : c.access (x+312) 8 := ⟨rfl,(.inr fit221)⟩
  have value221 : loadWord p m221 (x+312) = v := by
    rw [readView]
    simp only [m221,kept_view,store_view e]
    exact val215
  let m222 := advanceRegister c.base 221 m221 .x15 (v)
  obtain ⟨h221,l222⟩ := l221.load (j:=222) (ptr:=x) (a:=x+312) (word:=v) e
    (.Regidx 11) (.Regidx 15) 312 .x15 id rfl ok221 (e.readAligned _ _ ok221) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p221_11)) value221 put15 rfl (by decide) rfl
  have r221 : Recorded c (event c.base 221 (some (x+312,8))) m221 m222 := by
    apply h221.recorded
    change event c.base 221 ((m221.regs.get? .x11).map fun a => (a+312#64,8)) = _
    rw [p221_11]; rfl
  have p222_15 : m222.regs.get? .x15 = some (v) := by
    simp (disch := decide) only [m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in6]
  have ex222 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 222 m222) _ (.Regidx 15) (.Regidx 15) .ADDI (v) 4095
    (reg15 _ _ ((prepare_read (by decide)).trans p222_15)) (put15 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex222
  let m223 := advanceRegister c.base 222 m222 .x15 ((v - 1))
  obtain ⟨h222,l223⟩ := l222.writeReg (j:=223) e .x15 ((v - 1)) rfl (by decide) rfl ex222
  have r222 : Recorded c (event c.base 222) m222 m223 := h222.recorded rfl
  have p223_11 : m223.regs.get? .x11 = some (x) := by
    simp (disch := decide) only [m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in6]
  have p223_15 : m223.regs.get? .x15 = some ((v - 1)) := by
    simp (disch := decide) only [m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in6]
  have ok223 : c.writable (x+312) := (.inr fit223)
  let m224 := storeAdvanced p c.base 223 m223 (x+312) ((v - 1))
  obtain ⟨h223,l224⟩ := l223.store (j:=224) (ptr:=x) (a:=x+312) (word:=(v - 1)) e
    (.Regidx 15) (.Regidx 11) 312 rfl ok223 (e.writeAligned _ ok223) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p223_11)) (reg15 _ _ ((prepare_read (by decide)).trans p223_15)) rfl
  have r223 : Recorded c (event c.base 223 (some (x+312,8))) m223 m224 := by
    apply h223.recorded
    change event c.base 223 ((m223.regs.get? .x11).map fun a => (a+312#64,8)) = _
    rw [p223_11]; rfl
  have fr222 : Same c p s m222 := Same.advance h.frame c.base 221 .x15 (v)
  have fr223 : Same c p s m223 := Same.advance fr222 c.base 222 .x15 ((v - 1))
  have fr224 : Same c p s m224 := store_frame e fr223 ok223
  have mem : view p m224 = ((view p t).write64 (x+312) ((v - 1))) := by
    simp only [m224,m223,m222,m221,kept_view,store_view e]
  have saved : Slots c s (view p m224) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+312) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit223 y hx))))]
  refine ⟨m224,(r221 (r222 (r223 (.done _)))),⟨⟨l224.stable,fr224,saved⟩,l224.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m224,m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in6]


theorem checkUnused (e : Boundary c p s) (peers fanout flags mesh : Word)
    (h : At c p s t (c.base+896))
    (in1 : t.regs.get? .x11 = some (x))
    (in5 : t.regs.get? .x15 = some (peers))
    (in6 : t.regs.get? .x16 = some (fanout))
    (fit224 : c.a.readWord (x+8))
    (val218 : (view p t).read64 (x+8) = flags)
    (fit225 : c.a.readWord (x+288))
    (val219 : (view p t).read64 (x+288) = mesh) :
    ∃ u, Segment c.base c.caller t (checkUnusedEvents c x) u ∧ At c p s u (c.base+916) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = some (x) ∧
      u.regs.get? .x14 = some ((((flags ||| mesh) ||| fanout) ||| peers)) := by
  let m224 := t
  have l224 : Live c p s m224 224 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p224_11 : m224.regs.get? .x11 = some (x) := by
    simp (disch := decide) only [m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have ok224 : c.access (x+8) 8 := ⟨rfl,(.inr fit224)⟩
  have value224 : loadWord p m224 (x+8) = flags := by
    rw [readView]
    simp only [m224,kept_view,store_view e]
    exact val218
  let m225 := advanceRegister c.base 224 m224 .x14 (flags)
  obtain ⟨h224,l225⟩ := l224.load (j:=225) (ptr:=x) (a:=x+8) (word:=flags) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok224 (e.readAligned _ _ ok224) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p224_11)) value224 put14 rfl (by decide) rfl
  have r224 : Recorded c (event c.base 224 (some (x+8,8))) m224 m225 := by
    apply h224.recorded
    change event c.base 224 ((m224.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p224_11]; rfl
  have p225_11 : m225.regs.get? .x11 = some (x) := by
    simp (disch := decide) only [m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have ok225 : c.access (x+288) 8 := ⟨rfl,(.inr fit225)⟩
  have value225 : loadWord p m225 (x+288) = mesh := by
    rw [readView]
    simp only [m225,m224,kept_view,store_view e]
    exact val219
  let m226 := advanceRegister c.base 225 m225 .x17 (mesh)
  obtain ⟨h225,l226⟩ := l225.load (j:=226) (ptr:=x) (a:=x+288) (word:=mesh) e
    (.Regidx 11) (.Regidx 17) 288 .x17 id rfl ok225 (e.readAligned _ _ ok225) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p225_11)) value225 put17 rfl (by decide) rfl
  have r225 : Recorded c (event c.base 225 (some (x+288,8))) m225 m226 := by
    apply h225.recorded
    change event c.base 225 ((m225.regs.get? .x11).map fun a => (a+288#64,8)) = _
    rw [p225_11]; rfl
  have p226_14 : m226.regs.get? .x14 = some (flags) := by
    simp (disch := decide) only [m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have p226_17 : m226.regs.get? .x17 = some (mesh) := by
    simp (disch := decide) only [m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have ex226 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 226 m226) _ (.Regidx 14) (.Regidx 17) (.Regidx 14) .OR (flags) (mesh)
    (reg14 _ _ ((prepare_read (by decide)).trans p226_14)) (reg17 _ _ ((prepare_read (by decide)).trans p226_17)) (put14 _ _)
  let m227 := advanceRegister c.base 226 m226 .x14 ((flags ||| mesh))
  obtain ⟨h226,l227⟩ := l226.writeReg (j:=227) e .x14 ((flags ||| mesh)) rfl (by decide) rfl ex226
  have r226 : Recorded c (event c.base 226) m226 m227 := h226.recorded rfl
  have p227_14 : m227.regs.get? .x14 = some ((flags ||| mesh)) := by
    simp (disch := decide) only [m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have p227_16 : m227.regs.get? .x16 = some (fanout) := by
    simp (disch := decide) only [m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have ex227 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 227 m227) _ (.Regidx 14) (.Regidx 16) (.Regidx 14) .OR ((flags ||| mesh)) (fanout)
    (reg14 _ _ ((prepare_read (by decide)).trans p227_14)) (reg16 _ _ ((prepare_read (by decide)).trans p227_16)) (put14 _ _)
  let m228 := advanceRegister c.base 227 m227 .x14 (((flags ||| mesh) ||| fanout))
  obtain ⟨h227,l228⟩ := l227.writeReg (j:=228) e .x14 (((flags ||| mesh) ||| fanout)) rfl (by decide) rfl ex227
  have r227 : Recorded c (event c.base 227) m227 m228 := h227.recorded rfl
  have p228_14 : m228.regs.get? .x14 = some (((flags ||| mesh) ||| fanout)) := by
    simp (disch := decide) only [m228,m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have p228_15 : m228.regs.get? .x15 = some (peers) := by
    simp (disch := decide) only [m228,m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]
  have ex228 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 228 m228) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .OR (((flags ||| mesh) ||| fanout)) (peers)
    (reg14 _ _ ((prepare_read (by decide)).trans p228_14)) (reg15 _ _ ((prepare_read (by decide)).trans p228_15)) (put14 _ _)
  let m229 := advanceRegister c.base 228 m228 .x14 ((((flags ||| mesh) ||| fanout) ||| peers))
  obtain ⟨h228,l229⟩ := l228.writeReg (j:=229) e .x14 ((((flags ||| mesh) ||| fanout) ||| peers)) rfl (by decide) rfl ex228
  have r228 : Recorded c (event c.base 228) m228 m229 := h228.recorded rfl
  have fr225 : Same c p s m225 := Same.advance h.frame c.base 224 .x14 (flags)
  have fr226 : Same c p s m226 := Same.advance fr225 c.base 225 .x17 (mesh)
  have fr227 : Same c p s m227 := Same.advance fr226 c.base 226 .x14 ((flags ||| mesh))
  have fr228 : Same c p s m228 := Same.advance fr227 c.base 227 .x14 (((flags ||| mesh) ||| fanout))
  have fr229 : Same c p s m229 := Same.advance fr228 c.base 228 .x14 ((((flags ||| mesh) ||| fanout) ||| peers))
  have mem : view p m229 = (view p t) := by
    simp only [m229,m228,m227,m226,m225,m224,kept_view,store_view e]
  have saved : Slots c s (view p m229) := by
    simp only [mem]
    exact h.saved
  refine ⟨m229,(r224 (r225 (r226 (r227 (r228 (.done _)))))),⟨⟨l229.stable,fr229,saved⟩,l229.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m229,m228,m227,m226,m225,m224,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in5,in6]


theorem release (e : Boundary c p s)
    (h : At c p s t (c.base+920))
    (in1 : t.regs.get? .x11 = some (x))
    (in4 : t.regs.get? .x14 = some (0#64))
    (fit230 : c.a.editWord (x)) :
    ∃ u, Segment c.base c.caller t (releaseEvents c x) u ∧ At c p s u (c.base+924) ∧
      (view p u) = ((view p t).write64 (x) (0#64)) := by
  let m230 := t
  have l230 : Live c p s m230 230 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p230_11 : m230.regs.get? .x11 = some (x) := by
    simp (disch := decide) only [m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4]
  have p230_14 : m230.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4]
  have ok230 : c.writable (x) := (.inr fit230)
  let m231 := storeAdvanced p c.base 230 m230 (x) (0#64)
  obtain ⟨h230,l231⟩ := l230.store (j:=231) (ptr:=x) (a:=x) (word:=0#64) e
    (.Regidx 14) (.Regidx 11) 0 rfl ok230 (e.writeAligned _ ok230) (by change x + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p230_11)) (reg14 _ _ ((prepare_read (by decide)).trans p230_14)) rfl
  have r230 : Recorded c (event c.base 230 (some (x,8))) m230 m231 := by
    apply h230.recorded
    change event c.base 230 ((m230.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p230_11]; simp
  have fr231 : Same c p s m231 := store_frame e h.frame ok230
  have mem : view p m231 = ((view p t).write64 (x) (0#64)) := by
    simp only [m231,m230,kept_view,store_view e]
  have saved : Slots c s (view p m231) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit230 y hx))))]
  refine ⟨m231,(r230 (.done _)),⟨⟨l231.stable,fr231,saved⟩,l231.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4]


end Libp2p.RpcSub.RISCV64
