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
theorem tables (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+64))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (StreamFree.index r.free))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val15 : (view p t).read64 (c.a.state+1312) = word r.free.streams) :
    ∃ u, Segment c.base c.caller t (tablesEvents c) u ∧ At c p s u (c.base+80) ∧
      (view p u) = ((view p t).write64 (c.frame+88) (StreamFree.index r.free)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some ((StreamFree.index r.free * (368#64))) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m16 := t
  have l16 : Live c p s m16 16 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p16_2 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p16_13 : m16.regs.get? .x13 = some (StreamFree.index r.free) := by
    simp (disch := decide) only [m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok16 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m17 := storeAdvanced p c.base 16 m16 (c.frame+88) (StreamFree.index r.free)
  obtain ⟨h16,l17⟩ := l16.store (j:=17) (ptr:=c.frame) (a:=c.frame+88) (word:=StreamFree.index r.free) e
    (.Regidx 13) (.Regidx 2) 88 rfl ok16 (e.writeAligned _ ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16_2)) (reg13 _ _ ((prepare_read (by decide)).trans p16_13)) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+88,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p16_2]; rfl
  have p17_10 : m17.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok17 : c.access (c.a.state+1312) 8 := ⟨rfl,(.inr (.config 1312 (by decide) (by decide)))⟩
  have value17 : loadWord p m17 (c.a.state+1312) = word r.free.streams := by
    rw [readView]
    simp only [m17,m16,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.config 1312 (by decide) (by decide)) hy)))]
    exact val15
  let m18 := advanceRegister c.base 17 m17 .x15 (word r.free.streams)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.a.state) (a:=c.a.state+1312) (word:=word r.free.streams) e
    (.Regidx 10) (.Regidx 15) 1312 .x15 id rfl ok17 (e.readAligned _ _ ok17) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p17_10)) value17 put15 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.a.state+1312,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x10).map fun a => (a+1312#64,8)) = _
    rw [p17_10]; rfl
  have ex18 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 18 m18) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 368
    rfl (put16 _ _)
  let m19 := advanceRegister c.base 18 m18 .x16 ((368#64))
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x16 ((368#64)) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_13 : m19.regs.get? .x13 = some (StreamFree.index r.free) := by
    simp (disch := decide) only [m19,m18,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p19_16 : m19.regs.get? .x16 = some ((368#64)) := by
    simp (disch := decide) only [m19,m18,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex19 := ShellSize.RISCV64.execute_multiply (prepared c.base 19 m19) (.Regidx 13) (.Regidx 16) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans p19_13)) (reg16 _ _ ((prepare_read (by decide)).trans p19_16)) (put13 _ _)
  let m20 := advanceRegister c.base 19 m19 .x13 ((StreamFree.index r.free * (368#64)))
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x13 ((StreamFree.index r.free * (368#64))) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have fr17 : Same c p s m17 := store_frame e h.frame ok16
  have fr18 : Same c p s m18 := Same.advance fr17 c.base 17 .x15 (word r.free.streams)
  have fr19 : Same c p s m19 := Same.advance fr18 c.base 18 .x16 ((368#64))
  have fr20 : Same c p s m20 := Same.advance fr19 c.base 19 .x13 ((StreamFree.index r.free * (368#64)))
  have mem : view p m20 = ((view p t).write64 (c.frame+88) (StreamFree.index r.free)) := by
    simp only [m20,m19,m18,m17,m16,kept_view,store_view e]
  have saved : Slots c s (view p m20) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (StreamFree.index r.free))
  refine ⟨m20,(r16 (r17 (r18 (r19 (.done _))))),⟨⟨l20.stable,fr20,saved⟩,l20.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]

theorem streamOffset (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+80))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (word r.free.streams)) :
    ∃ u, Segment c.base c.caller t (streamOffsetEvents c) u ∧ At c p s u (c.base+84) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some ((x + word r.free.streams)) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m20 := t
  have l20 : Live c p s m20 20 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p20_13 : m20.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p20_15 : m20.regs.get? .x15 = some (word r.free.streams) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex20 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 20 m20) _ (.Regidx 13) (.Regidx 15) (.Regidx 13) .ADD (x) (word r.free.streams)
    (reg13 _ _ ((prepare_read (by decide)).trans p20_13)) (reg15 _ _ ((prepare_read (by decide)).trans p20_15)) (put13 _ _)
  let m21 := advanceRegister c.base 20 m20 .x13 ((x + word r.free.streams))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x13 ((x + word r.free.streams)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have fr21 : Same c p s m21 := Same.advance h.frame c.base 20 .x13 ((x + word r.free.streams))
  have mem : view p m21 = (view p t) := by
    simp only [m21,m20,kept_view,store_view e]
  have saved : Slots c s (view p m21) := by
    simp only [mem]
    exact h.saved
  refine ⟨m21,(r20 (.done _)),⟨⟨l21.stable,fr21,saved⟩,l21.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]

theorem streamPointer (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+84))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (StreamKill.slot r))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (word r.free.streams)) :
    ∃ u, Segment c.base c.caller t (streamPointerEvents c) u ∧ At c p s u (c.base+92) ∧
      (view p u) = ((view p t).write64 (c.frame+64) (StreamKill.slot r)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some ((StreamKill.slot r + c.a.state)) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m21 := t
  have l21 : Live c p s m21 21 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p21_2 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p21_13 : m21.regs.get? .x13 = some (StreamKill.slot r) := by
    simp (disch := decide) only [m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok21 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m22 := storeAdvanced p c.base 21 m21 (c.frame+64) (StreamKill.slot r)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (ptr:=c.frame) (a:=c.frame+64) (word:=StreamKill.slot r) e
    (.Regidx 13) (.Regidx 2) 64 rfl ok21 (e.writeAligned _ ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p21_2)) (reg13 _ _ ((prepare_read (by decide)).trans p21_13)) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+64,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p21_2]; rfl
  have p22_13 : m22.regs.get? .x13 = some (StreamKill.slot r) := by
    simp (disch := decide) only [m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p22_10 : m22.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex22 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 22 m22) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) .ADD (StreamKill.slot r) (c.a.state)
    (reg13 _ _ ((prepare_read (by decide)).trans p22_13)) (reg10 _ _ ((prepare_read (by decide)).trans p22_10)) (put13 _ _)
  let m23 := advanceRegister c.base 22 m22 .x13 ((StreamKill.slot r + c.a.state))
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x13 ((StreamKill.slot r + c.a.state)) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have fr22 : Same c p s m22 := store_frame e h.frame ok21
  have fr23 : Same c p s m23 := Same.advance fr22 c.base 22 .x13 ((StreamKill.slot r + c.a.state))
  have mem : view p m23 = ((view p t).write64 (c.frame+64) (StreamKill.slot r)) := by
    simp only [m23,m22,m21,kept_view,store_view e]
  have saved : Slots c s (view p m23) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (StreamKill.slot r))
  refine ⟨m23,(r21 (r22 (.done _))),⟨⟨l23.stable,fr23,saved⟩,l23.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]

theorem following (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+240))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (in7 : t.regs.get? .x17 = some (r.free.next)) :
    ∃ u, Segment c.base c.caller t (followingEvents c) u ∧ At c p s u (c.base+260) ∧
      (view p u) = ((view p t).write64 (c.frame+112) ((((r.free.next * (368#64)) + word r.free.streams) + 120))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) := by
  let m60 := t
  have l60 : Live c p s m60 60 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex60 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 60 m60) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 368
    rfl (put16 _ _)
  let m61 := advanceRegister c.base 60 m60 .x16 ((368#64))
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x16 ((368#64)) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have p61_17 : m61.regs.get? .x17 = some (r.free.next) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p61_16 : m61.regs.get? .x16 = some ((368#64)) := by
    simp (disch := decide) only [m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex61 := ShellSize.RISCV64.execute_multiply (prepared c.base 61 m61) (.Regidx 17) (.Regidx 16) (.Regidx 17) _ _ _
    (reg17 _ _ ((prepare_read (by decide)).trans p61_17)) (reg16 _ _ ((prepare_read (by decide)).trans p61_16)) (put17 _ _)
  let m62 := advanceRegister c.base 61 m61 .x17 ((r.free.next * (368#64)))
  obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x17 ((r.free.next * (368#64))) rfl (by decide) rfl ex61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  have p62_17 : m62.regs.get? .x17 = some ((r.free.next * (368#64))) := by
    simp (disch := decide) only [m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p62_15 : m62.regs.get? .x15 = some (word r.free.streams) := by
    simp (disch := decide) only [m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex62 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 62 m62) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .ADD ((r.free.next * (368#64))) (word r.free.streams)
    (reg17 _ _ ((prepare_read (by decide)).trans p62_17)) (reg15 _ _ ((prepare_read (by decide)).trans p62_15)) (put17 _ _)
  let m63 := advanceRegister c.base 62 m62 .x17 (((r.free.next * (368#64)) + word r.free.streams))
  obtain ⟨h62,l63⟩ := l62.writeReg (j:=63) e .x17 (((r.free.next * (368#64)) + word r.free.streams)) rfl (by decide) rfl ex62
  have r62 : Recorded c (event c.base 62) m62 m63 := h62.recorded rfl
  have p63_17 : m63.regs.get? .x17 = some (((r.free.next * (368#64)) + word r.free.streams)) := by
    simp (disch := decide) only [m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex63 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 63 m63) _ (.Regidx 17) (.Regidx 17) .ADDI (((r.free.next * (368#64)) + word r.free.streams)) 120
    (reg17 _ _ ((prepare_read (by decide)).trans p63_17)) (put17 _ _)
  let m64 := advanceRegister c.base 63 m63 .x17 ((((r.free.next * (368#64)) + word r.free.streams) + 120))
  obtain ⟨h63,l64⟩ := l63.writeReg (j:=64) e .x17 ((((r.free.next * (368#64)) + word r.free.streams) + 120)) rfl (by decide) rfl ex63
  have r63 : Recorded c (event c.base 63) m63 m64 := h63.recorded rfl
  have p64_2 : m64.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p64_17 : m64.regs.get? .x17 = some ((((r.free.next * (368#64)) + word r.free.streams) + 120)) := by
    simp (disch := decide) only [m64,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ok64 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m65 := storeAdvanced p c.base 64 m64 (c.frame+112) ((((r.free.next * (368#64)) + word r.free.streams) + 120))
  obtain ⟨h64,l65⟩ := l64.store (j:=65) (ptr:=c.frame) (a:=c.frame+112) (word:=(((r.free.next * (368#64)) + word r.free.streams) + 120)) e
    (.Regidx 17) (.Regidx 2) 112 rfl ok64 (e.writeAligned _ ok64) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p64_2)) (reg17 _ _ ((prepare_read (by decide)).trans p64_17)) rfl
  have r64 : Recorded c (event c.base 64 (some (c.frame+112,8))) m64 m65 := by
    apply h64.recorded
    change event c.base 64 ((m64.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p64_2]; rfl
  have fr61 : Same c p s m61 := Same.advance h.frame c.base 60 .x16 ((368#64))
  have fr62 : Same c p s m62 := Same.advance fr61 c.base 61 .x17 ((r.free.next * (368#64)))
  have fr63 : Same c p s m63 := Same.advance fr62 c.base 62 .x17 (((r.free.next * (368#64)) + word r.free.streams))
  have fr64 : Same c p s m64 := Same.advance fr63 c.base 63 .x17 ((((r.free.next * (368#64)) + word r.free.streams) + 120))
  have fr65 : Same c p s m65 := store_frame e fr64 ok64
  have mem : view p m65 = ((view p t).write64 (c.frame+112) ((((r.free.next * (368#64)) + word r.free.streams) + 120))) := by
    simp only [m65,m64,m63,m62,m61,m60,kept_view,store_view e]
  have saved : Slots c s (view p m65) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((r.free.next * (368#64)) + word r.free.streams) + 120)))
  refine ⟨m65,(r60 (r61 (r62 (r63 (r64 (.done _)))))),⟨⟨l65.stable,fr65,saved⟩,l65.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m65,m64,m63,m62,m61,m60,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]


end Libp2p.ConnTeardown.RISCV64
