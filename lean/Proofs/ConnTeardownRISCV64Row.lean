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
theorem readKind (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c p s t (c.base+260))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (val65 : (view p t).read64 (c.a.stream r+32) = r.kind) :
    ∃ u, Segment c.base c.caller t (readKindEvents c r) u ∧ At c p s u (c.base+276) ∧
      (view p u) = ((view p t).write64 (c.frame+120) ((0#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x16 = some ((r.kind - 1)) := by
  let m65 := t
  have l65 : Live c p s m65 65 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex65 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 65 m65) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same65 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same65] at ex65
  let m66 := advanceRegister c.base 65 m65 .x16 ((0#64))
  obtain ⟨h65,l66⟩ := l65.writeReg (j:=66) e .x16 ((0#64)) rfl (by decide) rfl ex65
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  have p66_2 : m66.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m66,m65,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p66_16 : m66.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m66,m65,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok66 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m67 := storeAdvanced p c.base 66 m66 (c.frame+120) ((0#64))
  obtain ⟨h66,l67⟩ := l66.store (j:=67) (ptr:=c.frame) (a:=c.frame+120) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok66 (e.writeAligned _ ok66) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p66_2)) (reg16 _ _ ((prepare_read (by decide)).trans p66_16)) rfl
  have r66 : Recorded c (event c.base 66 (some (c.frame+120,8))) m66 m67 := by
    apply h66.recorded
    change event c.base 66 ((m66.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p66_2]; rfl
  have p67_13 : m67.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m67,m66,m65,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok67 : c.access (c.a.stream r+32) 8 := ⟨rfl,(.inr (.streamField r member 32 (by decide) (by decide)))⟩
  have value67 : loadWord p m67 (c.a.stream r+32) = r.kind := by
    rw [readView]
    simp only [m67,m66,m65,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.stream r+32) (keepStore _ _ (p:=c.frame+120) (fun y hx hy => e.stackApart y (e.slot _ ⟨120,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 32 (by decide) (by decide)) hy)))]
    exact val65
  let m68 := advanceRegister c.base 67 m67 .x16 (r.kind)
  obtain ⟨h67,l68⟩ := l67.load (j:=68) (ptr:=c.a.stream r) (a:=c.a.stream r+32) (word:=r.kind) e
    (.Regidx 13) (.Regidx 16) 32 .x16 id rfl ok67 (e.readAligned _ _ ok67) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p67_13)) value67 put16 rfl (by decide) rfl
  have r67 : Recorded c (event c.base 67 (some (c.a.stream r+32,8))) m67 m68 := by
    apply h67.recorded
    change event c.base 67 ((m67.regs.get? .x13).map fun a => (a+32#64,8)) = _
    rw [p67_13]; rfl
  have p68_16 : m68.regs.get? .x16 = some (r.kind) := by
    simp (disch := decide) only [m68,m67,m66,m65,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex68 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 68 m68) _ (.Regidx 16) (.Regidx 16) .ADDI (r.kind) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p68_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex68
  let m69 := advanceRegister c.base 68 m68 .x16 ((r.kind - 1))
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x16 ((r.kind - 1)) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have fr66 : Same c p s m66 := Same.advance h.frame c.base 65 .x16 ((0#64))
  have fr67 : Same c p s m67 := store_frame e fr66 ok66
  have fr68 : Same c p s m68 := Same.advance fr67 c.base 67 .x16 (r.kind)
  have fr69 : Same c p s m69 := Same.advance fr68 c.base 68 .x16 ((r.kind - 1))
  have mem : view p m69 = ((view p t).write64 (c.frame+120) ((0#64))) := by
    simp only [m69,m68,m67,m66,m65,kept_view,store_view e]
  have saved : Slots c s (view p m69) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m69,(r65 (r66 (r67 (r68 (.done _))))),⟨⟨l69.stable,fr69,saved⟩,l69.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m69,m68,m67,m66,m65,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]

theorem readPeer (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c p s t (c.base+284))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (val68 : (view p t).read64 (c.a.stream r+56) = r.free.peer) :
    ∃ u, Segment c.base c.caller t (readPeerEvents c r) u ∧ At c p s u (c.base+288) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (r.free.peer) := by
  let m71 := t
  have l71 : Live c p s m71 71 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p71_13 : m71.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok71 : c.access (c.a.stream r+56) 8 := ⟨rfl,(.inr (.streamField r member 56 (by decide) (by decide)))⟩
  have value71 : loadWord p m71 (c.a.stream r+56) = r.free.peer := by
    rw [readView]
    simp only [m71,kept_view,store_view e]
    exact val68
  let m72 := advanceRegister c.base 71 m71 .x16 (r.free.peer)
  obtain ⟨h71,l72⟩ := l71.load (j:=72) (ptr:=c.a.stream r) (a:=c.a.stream r+56) (word:=r.free.peer) e
    (.Regidx 13) (.Regidx 16) 56 .x16 id rfl ok71 (e.readAligned _ _ ok71) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p71_13)) value71 put16 rfl (by decide) rfl
  have r71 : Recorded c (event c.base 71 (some (c.a.stream r+56,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x13).map fun a => (a+56#64,8)) = _
    rw [p71_13]; rfl
  have fr72 : Same c p s m72 := Same.advance h.frame c.base 71 .x16 (r.free.peer)
  have mem : view p m72 = (view p t) := by
    simp only [m72,m71,kept_view,store_view e]
  have saved : Slots c s (view p m72) := by
    simp only [mem]
    exact h.saved
  refine ⟨m72,(r71 (.done _)),⟨⟨l72.stable,fr72,saved⟩,l72.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]

theorem outgoing (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r) (present : word (StreamFree.gossip r.free) ≠ 0)
    (h : At c p s t (c.base+320))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (c.a.row r))
    (val76 : (view p t).read64 (c.a.row r+80) = r.free.outbound)
    (val78 : (view p t).read64 (c.a.row r+88) = r.free.inbound) :
    ∃ u, Segment c.base c.caller t (outgoingEvents c r) u ∧ At c p s u (c.base+336) ∧
      (view p u) = (((view p t).write64 (c.frame+200) (r.free.outbound)).write64 (c.frame+208) (r.free.inbound)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (c.a.row r) := by
  let m80 := t
  have l80 : Live c p s m80 80 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p80_16 : m80.regs.get? .x16 = some (c.a.row r) := by
    simp (disch := decide) only [m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok80 : c.access (c.a.row r+80) 8 := ⟨rfl,(.inr (.rowField r member present 80 (by decide) (by decide)))⟩
  have value80 : loadWord p m80 (c.a.row r+80) = r.free.outbound := by
    rw [readView]
    simp only [m80,kept_view,store_view e]
    exact val76
  let m81 := advanceRegister c.base 80 m80 .x17 (r.free.outbound)
  obtain ⟨h80,l81⟩ := l80.load (j:=81) (ptr:=c.a.row r) (a:=c.a.row r+80) (word:=r.free.outbound) e
    (.Regidx 16) (.Regidx 17) 80 .x17 id rfl ok80 (e.readAligned _ _ ok80) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p80_16)) value80 put17 rfl (by decide) rfl
  have r80 : Recorded c (event c.base 80 (some (c.a.row r+80,8))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x16).map fun a => (a+80#64,8)) = _
    rw [p80_16]; rfl
  have p81_2 : m81.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p81_17 : m81.regs.get? .x17 = some (r.free.outbound) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok81 : c.writable (c.frame+200) := (.inl ⟨200,by decide,by decide,by decide,rfl⟩)
  let m82 := storeAdvanced p c.base 81 m81 (c.frame+200) (r.free.outbound)
  obtain ⟨h81,l82⟩ := l81.store (j:=82) (ptr:=c.frame) (a:=c.frame+200) (word:=r.free.outbound) e
    (.Regidx 17) (.Regidx 2) 200 rfl ok81 (e.writeAligned _ ok81) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p81_2)) (reg17 _ _ ((prepare_read (by decide)).trans p81_17)) rfl
  have r81 : Recorded c (event c.base 81 (some (c.frame+200,8))) m81 m82 := by
    apply h81.recorded
    change event c.base 81 ((m81.regs.get? .x2).map fun a => (a+200#64,8)) = _
    rw [p81_2]; rfl
  have p82_16 : m82.regs.get? .x16 = some (c.a.row r) := by
    simp (disch := decide) only [m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok82 : c.access (c.a.row r+88) 8 := ⟨rfl,(.inr (.rowField r member present 88 (by decide) (by decide)))⟩
  have value82 : loadWord p m82 (c.a.row r+88) = r.free.inbound := by
    rw [readView]
    simp only [m82,m81,m80,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row r+88) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.rowField r member present 88 (by decide) (by decide)) hy)))]
    exact val78
  let m83 := advanceRegister c.base 82 m82 .x17 (r.free.inbound)
  obtain ⟨h82,l83⟩ := l82.load (j:=83) (ptr:=c.a.row r) (a:=c.a.row r+88) (word:=r.free.inbound) e
    (.Regidx 16) (.Regidx 17) 88 .x17 id rfl ok82 (e.readAligned _ _ ok82) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p82_16)) value82 put17 rfl (by decide) rfl
  have r82 : Recorded c (event c.base 82 (some (c.a.row r+88,8))) m82 m83 := by
    apply h82.recorded
    change event c.base 82 ((m82.regs.get? .x16).map fun a => (a+88#64,8)) = _
    rw [p82_16]; rfl
  have p83_2 : m83.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m83,m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p83_17 : m83.regs.get? .x17 = some (r.free.inbound) := by
    simp (disch := decide) only [m83,m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok83 : c.writable (c.frame+208) := (.inl ⟨208,by decide,by decide,by decide,rfl⟩)
  let m84 := storeAdvanced p c.base 83 m83 (c.frame+208) (r.free.inbound)
  obtain ⟨h83,l84⟩ := l83.store (j:=84) (ptr:=c.frame) (a:=c.frame+208) (word:=r.free.inbound) e
    (.Regidx 17) (.Regidx 2) 208 rfl ok83 (e.writeAligned _ ok83) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p83_2)) (reg17 _ _ ((prepare_read (by decide)).trans p83_17)) rfl
  have r83 : Recorded c (event c.base 83 (some (c.frame+208,8))) m83 m84 := by
    apply h83.recorded
    change event c.base 83 ((m83.regs.get? .x2).map fun a => (a+208#64,8)) = _
    rw [p83_2]; rfl
  have fr81 : Same c p s m81 := Same.advance h.frame c.base 80 .x17 (r.free.outbound)
  have fr82 : Same c p s m82 := store_frame e fr81 ok81
  have fr83 : Same c p s m83 := Same.advance fr82 c.base 82 .x17 (r.free.inbound)
  have fr84 : Same c p s m84 := store_frame e fr83 ok83
  have mem : view p m84 = (((view p t).write64 (c.frame+200) (r.free.outbound)).write64 (c.frame+208) (r.free.inbound)) := by
    simp only [m84,m83,m82,m81,m80,kept_view,store_view e]
  have saved : Slots c s (view p m84) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) (r.free.outbound)) 208 (by decide) (by decide) (by decide) (r.free.inbound))
  refine ⟨m84,(r80 (r81 (r82 (r83 (.done _))))),⟨⟨l84.stable,fr84,saved⟩,l84.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m84,m83,m82,m81,m80,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]

theorem ready (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r) (present : word (StreamFree.gossip r.free) ≠ 0)
    (h : At c p s t (c.base+336))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (c.a.row r))
    (val80 : (view p t).read64 (c.a.row r+72) = r.free.flags) :
    ∃ u, Segment c.base c.caller t (readyEvents c r) u ∧ At c p s u (c.base+344) ∧
      (view p u) = ((view p t).write64 (c.frame+216) (r.free.flags)) ∧
      u.regs.get? .x10 = some (c.a.state) := by
  let m84 := t
  have l84 : Live c p s m84 84 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p84_16 : m84.regs.get? .x16 = some (c.a.row r) := by
    simp (disch := decide) only [m84,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok84 : c.access (c.a.row r+72) 8 := ⟨rfl,(.inr (.rowField r member present 72 (by decide) (by decide)))⟩
  have value84 : loadWord p m84 (c.a.row r+72) = r.free.flags := by
    rw [readView]
    simp only [m84,kept_view,store_view e]
    exact val80
  let m85 := advanceRegister c.base 84 m84 .x17 (r.free.flags)
  obtain ⟨h84,l85⟩ := l84.load (j:=85) (ptr:=c.a.row r) (a:=c.a.row r+72) (word:=r.free.flags) e
    (.Regidx 16) (.Regidx 17) 72 .x17 id rfl ok84 (e.readAligned _ _ ok84) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p84_16)) value84 put17 rfl (by decide) rfl
  have r84 : Recorded c (event c.base 84 (some (c.a.row r+72,8))) m84 m85 := by
    apply h84.recorded
    change event c.base 84 ((m84.regs.get? .x16).map fun a => (a+72#64,8)) = _
    rw [p84_16]; rfl
  have p85_2 : m85.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p85_17 : m85.regs.get? .x17 = some (r.free.flags) := by
    simp (disch := decide) only [m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok85 : c.writable (c.frame+216) := (.inl ⟨216,by decide,by decide,by decide,rfl⟩)
  let m86 := storeAdvanced p c.base 85 m85 (c.frame+216) (r.free.flags)
  obtain ⟨h85,l86⟩ := l85.store (j:=86) (ptr:=c.frame) (a:=c.frame+216) (word:=r.free.flags) e
    (.Regidx 17) (.Regidx 2) 216 rfl ok85 (e.writeAligned _ ok85) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p85_2)) (reg17 _ _ ((prepare_read (by decide)).trans p85_17)) rfl
  have r85 : Recorded c (event c.base 85 (some (c.frame+216,8))) m85 m86 := by
    apply h85.recorded
    change event c.base 85 ((m85.regs.get? .x2).map fun a => (a+216#64,8)) = _
    rw [p85_2]; rfl
  have fr85 : Same c p s m85 := Same.advance h.frame c.base 84 .x17 (r.free.flags)
  have fr86 : Same c p s m86 := store_frame e fr85 ok85
  have mem : view p m86 = ((view p t).write64 (c.frame+216) (r.free.flags)) := by
    simp only [m86,m85,m84,kept_view,store_view e]
  have saved : Slots c s (view p m86) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 216 (by decide) (by decide) (by decide) (r.free.flags))
  refine ⟨m86,(r84 (r85 (.done _))),⟨⟨l86.stable,fr86,saved⟩,l86.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m86,m85,m84,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]

theorem killArgs (e : Boundary c p s)
    (h : At c p s t (c.base+344))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (killArgsEvents c) u ∧ At c p s u (c.base+352) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.a.actions) := by
  let m86 := t
  have l86 : Live c p s m86 86 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p86_2 : m86.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex86 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 86 m86) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p86_2)) (put11 _ _)
  let m87 := advanceRegister c.base 86 m86 .x11 (c.frame+64)
  obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x11 (c.frame+64) rfl (by decide) rfl ex86
  have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl
  have p87_2 : m87.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m87,m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok87 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value87 : loadWord p m87 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m87,m86,kept_view,store_view e]
    exact h.saved.actions
  let m88 := advanceRegister c.base 87 m87 .x12 (c.a.actions)
  obtain ⟨h87,l88⟩ := l87.load (j:=88) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok87 (e.readAligned _ _ ok87) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p87_2)) value87 put12 rfl (by decide) rfl
  have r87 : Recorded c (event c.base 87 (some (c.frame+24,8))) m87 m88 := by
    apply h87.recorded
    change event c.base 87 ((m87.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p87_2]; rfl
  have fr87 : Same c p s m87 := Same.advance h.frame c.base 86 .x11 (c.frame+64)
  have fr88 : Same c p s m88 := Same.advance fr87 c.base 87 .x12 (c.a.actions)
  have mem : view p m88 = (view p t) := by
    simp only [m88,m87,m86,kept_view,store_view e]
  have saved : Slots c s (view p m88) := by
    simp only [mem]
    exact h.saved
  refine ⟨m88,(r86 (r87 (.done _))),⟨⟨l88.stable,fr88,saved⟩,l88.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


end Libp2p.ConnTeardown.RISCV64
