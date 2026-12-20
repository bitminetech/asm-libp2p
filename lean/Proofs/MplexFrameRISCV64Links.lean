import Models.MplexFrameRISCV64Events
import Proofs.MplexFrameRISCV64Scratch
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem copyStream (e : Boundary c p s)
    (h : At c p s t (c.base+484))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit24 : ∀ y, covers (c.a.row+24) 8 y → covers c.a.state c.a.extent y)
    (val119 : (view p t).read64 (c.a.row+24) = c.a.q.finish.kill.reset.flags)
    (fit96 : ∀ y, covers (c.a.row+96) 8 y → covers c.a.state c.a.extent y)
    (val121 : (view p t).read64 (c.a.row+96) = c.a.q.finish.kill.free.tail)
    (fit104 : ∀ y, covers (c.a.row+104) 8 y → covers c.a.state c.a.extent y)
    (val123 : (view p t).read64 (c.a.row+104) = c.a.q.finish.kill.free.bytes)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val125 : (view p t).read64 (c.a.row) = x) :
    ∃ u, Segment c.base c.caller t (copyStreamEvents c) u ∧ At c p s u (c.base+532) ∧
      (view p u) = ((((((view p t).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  let m121 := t
  have l121 : Live c p s m121 121 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p121_13 : m121.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok121 : c.access (c.a.row+24) 8 := ⟨rfl,(.inr (.stateWord fit24))⟩
  have value121 : loadWord p m121 (c.a.row+24) = c.a.q.finish.kill.reset.flags := by
    rw [readView]
    simp only [m121,kept_view,store_view e]
    exact val119
  let m122 := advanceRegister c.base 121 m121 .x16 (c.a.q.finish.kill.reset.flags)
  obtain ⟨h121,l122⟩ := l121.load (j:=122) (ptr:=c.a.row) (a:=c.a.row+24) (word:=c.a.q.finish.kill.reset.flags) e
    (.Regidx 13) (.Regidx 16) 24 .x16 id rfl ok121 (e.readAligned _ _ ok121) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p121_13)) value121 put16 rfl (by decide) rfl
  have r121 : Recorded c (event c.base 121 (some (c.a.row+24,8))) m121 m122 := by
    apply h121.recorded
    change event c.base 121 ((m121.regs.get? .x13).map fun a => (a+24#64,8)) = _
    rw [p121_13]; rfl
  have p122_2 : m122.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p122_16 : m122.regs.get? .x16 = some (c.a.q.finish.kill.reset.flags) := by
    simp (disch := decide) only [m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok122 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m123 := storeAdvanced p c.base 122 m122 (c.frame+128) (c.a.q.finish.kill.reset.flags)
  obtain ⟨h122,l123⟩ := l122.store (j:=123) (ptr:=c.frame) (a:=c.frame+128) (word:=c.a.q.finish.kill.reset.flags) e
    (.Regidx 16) (.Regidx 2) 128 rfl ok122 (e.writeAligned _ ok122) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p122_2)) (reg16 _ _ ((prepare_read (by decide)).trans p122_16)) rfl
  have r122 : Recorded c (event c.base 122 (some (c.frame+128,8))) m122 m123 := by
    apply h122.recorded
    change event c.base 122 ((m122.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p122_2]; rfl
  have p123_13 : m123.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok123 : c.access (c.a.row+96) 8 := ⟨rfl,(.inr (.stateWord fit96))⟩
  have value123 : loadWord p m123 (c.a.row+96) = c.a.q.finish.kill.free.tail := by
    rw [readView]
    simp only [m123,m122,m121,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+96) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit96) hy)))]
    exact val121
  let m124 := advanceRegister c.base 123 m123 .x16 (c.a.q.finish.kill.free.tail)
  obtain ⟨h123,l124⟩ := l123.load (j:=124) (ptr:=c.a.row) (a:=c.a.row+96) (word:=c.a.q.finish.kill.free.tail) e
    (.Regidx 13) (.Regidx 16) 96 .x16 id rfl ok123 (e.readAligned _ _ ok123) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p123_13)) value123 put16 rfl (by decide) rfl
  have r123 : Recorded c (event c.base 123 (some (c.a.row+96,8))) m123 m124 := by
    apply h123.recorded
    change event c.base 123 ((m123.regs.get? .x13).map fun a => (a+96#64,8)) = _
    rw [p123_13]; rfl
  have p124_2 : m124.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p124_16 : m124.regs.get? .x16 = some (c.a.q.finish.kill.free.tail) := by
    simp (disch := decide) only [m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok124 : c.writable (c.frame+136) := (.inl ⟨136,by decide,by decide,by decide,rfl⟩)
  let m125 := storeAdvanced p c.base 124 m124 (c.frame+136) (c.a.q.finish.kill.free.tail)
  obtain ⟨h124,l125⟩ := l124.store (j:=125) (ptr:=c.frame) (a:=c.frame+136) (word:=c.a.q.finish.kill.free.tail) e
    (.Regidx 16) (.Regidx 2) 136 rfl ok124 (e.writeAligned _ ok124) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p124_2)) (reg16 _ _ ((prepare_read (by decide)).trans p124_16)) rfl
  have r124 : Recorded c (event c.base 124 (some (c.frame+136,8))) m124 m125 := by
    apply h124.recorded
    change event c.base 124 ((m124.regs.get? .x2).map fun a => (a+136#64,8)) = _
    rw [p124_2]; rfl
  have p125_13 : m125.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok125 : c.access (c.a.row+104) 8 := ⟨rfl,(.inr (.stateWord fit104))⟩
  have value125 : loadWord p m125 (c.a.row+104) = c.a.q.finish.kill.free.bytes := by
    rw [readView]
    simp only [m125,m124,m123,m122,m121,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy))), Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy)))]
    exact val123
  let m126 := advanceRegister c.base 125 m125 .x16 (c.a.q.finish.kill.free.bytes)
  obtain ⟨h125,l126⟩ := l125.load (j:=126) (ptr:=c.a.row) (a:=c.a.row+104) (word:=c.a.q.finish.kill.free.bytes) e
    (.Regidx 13) (.Regidx 16) 104 .x16 id rfl ok125 (e.readAligned _ _ ok125) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p125_13)) value125 put16 rfl (by decide) rfl
  have r125 : Recorded c (event c.base 125 (some (c.a.row+104,8))) m125 m126 := by
    apply h125.recorded
    change event c.base 125 ((m125.regs.get? .x13).map fun a => (a+104#64,8)) = _
    rw [p125_13]; rfl
  have p126_2 : m126.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p126_16 : m126.regs.get? .x16 = some (c.a.q.finish.kill.free.bytes) := by
    simp (disch := decide) only [m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok126 : c.writable (c.frame+144) := (.inl ⟨144,by decide,by decide,by decide,rfl⟩)
  let m127 := storeAdvanced p c.base 126 m126 (c.frame+144) (c.a.q.finish.kill.free.bytes)
  obtain ⟨h126,l127⟩ := l126.store (j:=127) (ptr:=c.frame) (a:=c.frame+144) (word:=c.a.q.finish.kill.free.bytes) e
    (.Regidx 16) (.Regidx 2) 144 rfl ok126 (e.writeAligned _ ok126) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p126_2)) (reg16 _ _ ((prepare_read (by decide)).trans p126_16)) rfl
  have r126 : Recorded c (event c.base 126 (some (c.frame+144,8))) m126 m127 := by
    apply h126.recorded
    change event c.base 126 ((m126.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p126_2]; rfl
  have p127_13 : m127.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok127 : c.access (c.a.row) 8 := ⟨rfl,(.inr (.stateWord fit0))⟩
  have value127 : loadWord p m127 (c.a.row) = x := by
    rw [readView]
    simp only [m127,m126,m125,m124,m123,m122,m121,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+144) (fun y hx hy => e.stackApart y (e.slot _ ⟨144,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy)))]
    exact val125
  let m128 := advanceRegister c.base 127 m127 .x16 (x)
  obtain ⟨h127,l128⟩ := l127.load (j:=128) (ptr:=c.a.row) (a:=c.a.row) (word:=x) e
    (.Regidx 13) (.Regidx 16) 0 .x16 id rfl ok127 (e.readAligned _ _ ok127) (by change c.a.row + 0#64 = _; simp)
    (reg13 _ _ ((prepare_read (by decide)).trans p127_13)) value127 put16 rfl (by decide) rfl
  have r127 : Recorded c (event c.base 127 (some (c.a.row,8))) m127 m128 := by
    apply h127.recorded
    change event c.base 127 ((m127.regs.get? .x13).map fun a => (a+0#64,8)) = _
    rw [p127_13]; simp
  have p128_16 : m128.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex128 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 128 m128) _ (.Regidx 16) (.Regidx 16) .SLLI (x) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p128_16)) (put16 _ _)
  let m129 := advanceRegister c.base 128 m128 .x16 ((x <<< 32))
  obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x16 ((x <<< 32)) rfl (by decide) rfl ex128
  have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
  have p129_16 : m129.regs.get? .x16 = some ((x <<< 32)) := by
    simp (disch := decide) only [m129,m128,m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex129 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 129 m129) _ (.Regidx 16) (.Regidx 16) .SRLI ((x <<< 32)) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p129_16)) (put16 _ _)
  let m130 := advanceRegister c.base 129 m129 .x16 (((x <<< 32) >>> 32))
  obtain ⟨h129,l130⟩ := l129.writeReg (j:=130) e .x16 (((x <<< 32) >>> 32)) rfl (by decide) rfl ex129
  have r129 : Recorded c (event c.base 129) m129 m130 := h129.recorded rfl
  have p130_2 : m130.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m130,m129,m128,m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p130_16 : m130.regs.get? .x16 = some (((x <<< 32) >>> 32)) := by
    simp (disch := decide) only [m130,m129,m128,m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok130 : c.writable (c.frame+152) := (.inl ⟨152,by decide,by decide,by decide,rfl⟩)
  let m131 := storeAdvanced p c.base 130 m130 (c.frame+152) (((x <<< 32) >>> 32))
  obtain ⟨h130,l131⟩ := l130.store (j:=131) (ptr:=c.frame) (a:=c.frame+152) (word:=((x <<< 32) >>> 32)) e
    (.Regidx 16) (.Regidx 2) 152 rfl ok130 (e.writeAligned _ ok130) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p130_2)) (reg16 _ _ ((prepare_read (by decide)).trans p130_16)) rfl
  have r130 : Recorded c (event c.base 130 (some (c.frame+152,8))) m130 m131 := by
    apply h130.recorded
    change event c.base 130 ((m130.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p130_2]; rfl
  have ex131 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 131 m131) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 4095
    rfl (put16 _ _)
  let m132 := advanceRegister c.base 131 m131 .x16 ((-1#64))
  obtain ⟨h131,l132⟩ := l131.writeReg (j:=132) e .x16 ((-1#64)) rfl (by decide) rfl ex131
  have r131 : Recorded c (event c.base 131) m131 m132 := h131.recorded rfl
  have p132_2 : m132.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p132_16 : m132.regs.get? .x16 = some ((-1#64)) := by
    simp (disch := decide) only [m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok132 : c.writable (c.frame+192) := (.inl ⟨192,by decide,by decide,by decide,rfl⟩)
  let m133 := storeAdvanced p c.base 132 m132 (c.frame+192) ((-1#64))
  obtain ⟨h132,l133⟩ := l132.store (j:=133) (ptr:=c.frame) (a:=c.frame+192) (word:=(-1#64)) e
    (.Regidx 16) (.Regidx 2) 192 rfl ok132 (e.writeAligned _ ok132) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p132_2)) (reg16 _ _ ((prepare_read (by decide)).trans p132_16)) rfl
  have r132 : Recorded c (event c.base 132 (some (c.frame+192,8))) m132 m133 := by
    apply h132.recorded
    change event c.base 132 ((m132.regs.get? .x2).map fun a => (a+192#64,8)) = _
    rw [p132_2]; rfl
  have fr122 : Same c p s m122 := Same.advance h.frame c.base 121 .x16 (c.a.q.finish.kill.reset.flags)
  have fr123 : Same c p s m123 := store_frame e fr122 ok122
  have fr124 : Same c p s m124 := Same.advance fr123 c.base 123 .x16 (c.a.q.finish.kill.free.tail)
  have fr125 : Same c p s m125 := store_frame e fr124 ok124
  have fr126 : Same c p s m126 := Same.advance fr125 c.base 125 .x16 (c.a.q.finish.kill.free.bytes)
  have fr127 : Same c p s m127 := store_frame e fr126 ok126
  have fr128 : Same c p s m128 := Same.advance fr127 c.base 127 .x16 (x)
  have fr129 : Same c p s m129 := Same.advance fr128 c.base 128 .x16 ((x <<< 32))
  have fr130 : Same c p s m130 := Same.advance fr129 c.base 129 .x16 (((x <<< 32) >>> 32))
  have fr131 : Same c p s m131 := store_frame e fr130 ok130
  have fr132 : Same c p s m132 := Same.advance fr131 c.base 131 .x16 ((-1#64))
  have fr133 : Same c p s m133 := store_frame e fr132 ok132
  have mem : view p m133 = ((((((view p t).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) := by
    simp only [m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,m121,kept_view,store_view e]
  have saved : Slots c s (view p m133) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 128 (by decide) (by decide) (by decide) (c.a.q.finish.kill.reset.flags)) 136 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.tail)) 144 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.bytes)) 152 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 192 (by decide) (by decide) (by decide) ((-1#64)))
  refine ⟨m133,(r121 (r122 (r123 (r124 (r125 (r126 (r127 (r128 (r129 (r130 (r131 (r132 (.done _))))))))))))),⟨⟨l133.stable,fr133,saved⟩,l133.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,m121,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem loadPrev (e : Boundary c p s)
    (h : At c p s t (c.base+532))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit120 : ∀ y, covers (c.a.row+120) 8 y → covers c.a.state c.a.extent y)
    (val131 : (view p t).read64 (c.a.row+120) = c.a.q.finish.kill.free.prev)
    (fit1312 : ∀ y, covers (c.a.state+1312) 8 y → covers c.a.state c.a.extent y)
    (val133 : (view p t).read64 (c.a.state+1312) = word c.a.q.finish.kill.free.streams) :
    ∃ u, Segment c.base c.caller t (loadPrevEvents c) u ∧ At c p s u (c.base+544) ∧
      (view p u) = ((view p t).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) ∧
      u.regs.get? .x17 = some (c.a.q.finish.kill.free.prev) := by
  let m133 := t
  have l133 : Live c p s m133 133 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p133_13 : m133.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok133 : c.access (c.a.row+120) 8 := ⟨rfl,(.inr (.stateWord fit120))⟩
  have value133 : loadWord p m133 (c.a.row+120) = c.a.q.finish.kill.free.prev := by
    rw [readView]
    simp only [m133,kept_view,store_view e]
    exact val131
  let m134 := advanceRegister c.base 133 m133 .x17 (c.a.q.finish.kill.free.prev)
  obtain ⟨h133,l134⟩ := l133.load (j:=134) (ptr:=c.a.row) (a:=c.a.row+120) (word:=c.a.q.finish.kill.free.prev) e
    (.Regidx 13) (.Regidx 17) 120 .x17 id rfl ok133 (e.readAligned _ _ ok133) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p133_13)) value133 put17 rfl (by decide) rfl
  have r133 : Recorded c (event c.base 133 (some (c.a.row+120,8))) m133 m134 := by
    apply h133.recorded
    change event c.base 133 ((m133.regs.get? .x13).map fun a => (a+120#64,8)) = _
    rw [p133_13]; rfl
  have p134_2 : m134.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p134_17 : m134.regs.get? .x17 = some (c.a.q.finish.kill.free.prev) := by
    simp (disch := decide) only [m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok134 : c.writable (c.frame+168) := (.inl ⟨168,by decide,by decide,by decide,rfl⟩)
  let m135 := storeAdvanced p c.base 134 m134 (c.frame+168) (c.a.q.finish.kill.free.prev)
  obtain ⟨h134,l135⟩ := l134.store (j:=135) (ptr:=c.frame) (a:=c.frame+168) (word:=c.a.q.finish.kill.free.prev) e
    (.Regidx 17) (.Regidx 2) 168 rfl ok134 (e.writeAligned _ ok134) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p134_2)) (reg17 _ _ ((prepare_read (by decide)).trans p134_17)) rfl
  have r134 : Recorded c (event c.base 134 (some (c.frame+168,8))) m134 m135 := by
    apply h134.recorded
    change event c.base 134 ((m134.regs.get? .x2).map fun a => (a+168#64,8)) = _
    rw [p134_2]; rfl
  have p135_10 : m135.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok135 : c.access (c.a.state+1312) 8 := ⟨rfl,(.inr (.stateWord fit1312))⟩
  have value135 : loadWord p m135 (c.a.state+1312) = word c.a.q.finish.kill.free.streams := by
    rw [readView]
    simp only [m135,m134,m133,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1312) hy)))]
    exact val133
  let m136 := advanceRegister c.base 135 m135 .x15 (word c.a.q.finish.kill.free.streams)
  obtain ⟨h135,l136⟩ := l135.load (j:=136) (ptr:=c.a.state) (a:=c.a.state+1312) (word:=word c.a.q.finish.kill.free.streams) e
    (.Regidx 10) (.Regidx 15) 1312 .x15 id rfl ok135 (e.readAligned _ _ ok135) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p135_10)) value135 put15 rfl (by decide) rfl
  have r135 : Recorded c (event c.base 135 (some (c.a.state+1312,8))) m135 m136 := by
    apply h135.recorded
    change event c.base 135 ((m135.regs.get? .x10).map fun a => (a+1312#64,8)) = _
    rw [p135_10]; rfl
  have fr134 : Same c p s m134 := Same.advance h.frame c.base 133 .x17 (c.a.q.finish.kill.free.prev)
  have fr135 : Same c p s m135 := store_frame e fr134 ok134
  have fr136 : Same c p s m136 := Same.advance fr135 c.base 135 .x15 (word c.a.q.finish.kill.free.streams)
  have mem : view p m136 = ((view p t).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) := by
    simp only [m136,m135,m134,m133,kept_view,store_view e]
  have saved : Slots c s (view p m136) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.prev))
  refine ⟨m136,(r133 (r134 (r135 (.done _)))),⟨⟨l136.stable,fr136,saved⟩,l136.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem linkPrev (e : Boundary c p s)
    (h : At c p s t (c.base+552))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in5 : t.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams))
    (in7 : t.regs.get? .x17 = some (c.a.q.finish.kill.free.prev)) :
    ∃ u, Segment c.base c.caller t (linkPrevEvents c) u ∧ At c p s u (c.base+572) ∧
      (view p u) = ((view p t).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) := by
  let m138 := t
  have l138 : Live c p s m138 138 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex138 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 138 m138) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 368
    rfl (put16 _ _)
  let m139 := advanceRegister c.base 138 m138 .x16 ((368#64))
  obtain ⟨h138,l139⟩ := l138.writeReg (j:=139) e .x16 ((368#64)) rfl (by decide) rfl ex138
  have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
  have p139_17 : m139.regs.get? .x17 = some (c.a.q.finish.kill.free.prev) := by
    simp (disch := decide) only [m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p139_16 : m139.regs.get? .x16 = some ((368#64)) := by
    simp (disch := decide) only [m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex139 := ShellSize.RISCV64.execute_multiply (prepared c.base 139 m139) (.Regidx 17) (.Regidx 16) (.Regidx 17) _ _ _
    (reg17 _ _ ((prepare_read (by decide)).trans p139_17)) (reg16 _ _ ((prepare_read (by decide)).trans p139_16)) (put17 _ _)
  let m140 := advanceRegister c.base 139 m139 .x17 ((c.a.q.finish.kill.free.prev * (368#64)))
  obtain ⟨h139,l140⟩ := l139.writeReg (j:=140) e .x17 ((c.a.q.finish.kill.free.prev * (368#64))) rfl (by decide) rfl ex139
  have r139 : Recorded c (event c.base 139) m139 m140 := h139.recorded rfl
  have p140_17 : m140.regs.get? .x17 = some ((c.a.q.finish.kill.free.prev * (368#64))) := by
    simp (disch := decide) only [m140,m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p140_15 : m140.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) := by
    simp (disch := decide) only [m140,m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex140 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 140 m140) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .ADD ((c.a.q.finish.kill.free.prev * (368#64))) (word c.a.q.finish.kill.free.streams)
    (reg17 _ _ ((prepare_read (by decide)).trans p140_17)) (reg15 _ _ ((prepare_read (by decide)).trans p140_15)) (put17 _ _)
  let m141 := advanceRegister c.base 140 m140 .x17 (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams))
  obtain ⟨h140,l141⟩ := l140.writeReg (j:=141) e .x17 (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams)) rfl (by decide) rfl ex140
  have r140 : Recorded c (event c.base 140) m140 m141 := h140.recorded rfl
  have p141_17 : m141.regs.get? .x17 = some (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams)) := by
    simp (disch := decide) only [m141,m140,m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex141 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 141 m141) _ (.Regidx 17) (.Regidx 17) .ADDI (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams)) 112
    (reg17 _ _ ((prepare_read (by decide)).trans p141_17)) (put17 _ _)
  let m142 := advanceRegister c.base 141 m141 .x17 ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  obtain ⟨h141,l142⟩ := l141.writeReg (j:=142) e .x17 ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)) rfl (by decide) rfl ex141
  have r141 : Recorded c (event c.base 141) m141 m142 := h141.recorded rfl
  have p142_2 : m142.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m142,m141,m140,m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p142_17 : m142.regs.get? .x17 = some ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)) := by
    simp (disch := decide) only [m142,m141,m140,m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ok142 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m143 := storeAdvanced p c.base 142 m142 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  obtain ⟨h142,l143⟩ := l142.store (j:=143) (ptr:=c.frame) (a:=c.frame+104) (word:=(((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)) e
    (.Regidx 17) (.Regidx 2) 104 rfl ok142 (e.writeAligned _ ok142) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p142_2)) (reg17 _ _ ((prepare_read (by decide)).trans p142_17)) rfl
  have r142 : Recorded c (event c.base 142 (some (c.frame+104,8))) m142 m143 := by
    apply h142.recorded
    change event c.base 142 ((m142.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p142_2]; rfl
  have fr139 : Same c p s m139 := Same.advance h.frame c.base 138 .x16 ((368#64))
  have fr140 : Same c p s m140 := Same.advance fr139 c.base 139 .x17 ((c.a.q.finish.kill.free.prev * (368#64)))
  have fr141 : Same c p s m141 := Same.advance fr140 c.base 140 .x17 (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams))
  have fr142 : Same c p s m142 := Same.advance fr141 c.base 141 .x17 ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  have fr143 : Same c p s m143 := store_frame e fr142 ok142
  have mem : view p m143 = ((view p t).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) := by
    simp only [m143,m142,m141,m140,m139,m138,kept_view,store_view e]
  have saved : Slots c s (view p m143) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)))
  refine ⟨m143,(r138 (r139 (r140 (r141 (r142 (.done _)))))),⟨⟨l143.stable,fr143,saved⟩,l143.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m143,m142,m141,m140,m139,m138,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]


theorem loadNext (e : Boundary c p s)
    (h : At c p s t (c.base+572))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in5 : t.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams))
    (fit112 : ∀ y, covers (c.a.row+112) 8 y → covers c.a.state c.a.extent y)
    (val141 : (view p t).read64 (c.a.row+112) = c.a.q.finish.kill.free.next) :
    ∃ u, Segment c.base c.caller t (loadNextEvents c) u ∧ At c p s u (c.base+588) ∧
      (view p u) = (((view p t).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) ∧
      u.regs.get? .x17 = some (c.a.q.finish.kill.free.next) := by
  let m143 := t
  have l143 : Live c p s m143 143 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p143_13 : m143.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m143,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok143 : c.access (c.a.row+112) 8 := ⟨rfl,(.inr (.stateWord fit112))⟩
  have value143 : loadWord p m143 (c.a.row+112) = c.a.q.finish.kill.free.next := by
    rw [readView]
    simp only [m143,kept_view,store_view e]
    exact val141
  let m144 := advanceRegister c.base 143 m143 .x17 (c.a.q.finish.kill.free.next)
  obtain ⟨h143,l144⟩ := l143.load (j:=144) (ptr:=c.a.row) (a:=c.a.row+112) (word:=c.a.q.finish.kill.free.next) e
    (.Regidx 13) (.Regidx 17) 112 .x17 id rfl ok143 (e.readAligned _ _ ok143) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p143_13)) value143 put17 rfl (by decide) rfl
  have r143 : Recorded c (event c.base 143 (some (c.a.row+112,8))) m143 m144 := by
    apply h143.recorded
    change event c.base 143 ((m143.regs.get? .x13).map fun a => (a+112#64,8)) = _
    rw [p143_13]; rfl
  have p144_2 : m144.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m144,m143,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p144_17 : m144.regs.get? .x17 = some (c.a.q.finish.kill.free.next) := by
    simp (disch := decide) only [m144,m143,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok144 : c.writable (c.frame+160) := (.inl ⟨160,by decide,by decide,by decide,rfl⟩)
  let m145 := storeAdvanced p c.base 144 m144 (c.frame+160) (c.a.q.finish.kill.free.next)
  obtain ⟨h144,l145⟩ := l144.store (j:=145) (ptr:=c.frame) (a:=c.frame+160) (word:=c.a.q.finish.kill.free.next) e
    (.Regidx 17) (.Regidx 2) 160 rfl ok144 (e.writeAligned _ ok144) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p144_2)) (reg17 _ _ ((prepare_read (by decide)).trans p144_17)) rfl
  have r144 : Recorded c (event c.base 144 (some (c.frame+160,8))) m144 m145 := by
    apply h144.recorded
    change event c.base 144 ((m144.regs.get? .x2).map fun a => (a+160#64,8)) = _
    rw [p144_2]; rfl
  have ex145 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 145 m145) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same145 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same145] at ex145
  let m146 := advanceRegister c.base 145 m145 .x16 ((0#64))
  obtain ⟨h145,l146⟩ := l145.writeReg (j:=146) e .x16 ((0#64)) rfl (by decide) rfl ex145
  have r145 : Recorded c (event c.base 145) m145 m146 := h145.recorded rfl
  have p146_2 : m146.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m146,m145,m144,m143,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p146_16 : m146.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m146,m145,m144,m143,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok146 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m147 := storeAdvanced p c.base 146 m146 (c.frame+112) ((0#64))
  obtain ⟨h146,l147⟩ := l146.store (j:=147) (ptr:=c.frame) (a:=c.frame+112) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 112 rfl ok146 (e.writeAligned _ ok146) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p146_2)) (reg16 _ _ ((prepare_read (by decide)).trans p146_16)) rfl
  have r146 : Recorded c (event c.base 146 (some (c.frame+112,8))) m146 m147 := by
    apply h146.recorded
    change event c.base 146 ((m146.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p146_2]; rfl
  have fr144 : Same c p s m144 := Same.advance h.frame c.base 143 .x17 (c.a.q.finish.kill.free.next)
  have fr145 : Same c p s m145 := store_frame e fr144 ok144
  have fr146 : Same c p s m146 := Same.advance fr145 c.base 145 .x16 ((0#64))
  have fr147 : Same c p s m147 := store_frame e fr146 ok146
  have mem : view p m147 = (((view p t).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) := by
    simp only [m147,m146,m145,m144,m143,kept_view,store_view e]
  have saved : Slots c s (view p m147) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 160 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m147,(r143 (r144 (r145 (r146 (.done _))))),⟨⟨l147.stable,fr147,saved⟩,l147.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m147,m146,m145,m144,m143,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]


theorem linkNext (e : Boundary c p s)
    (h : At c p s t (c.base+596))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in5 : t.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams))
    (in7 : t.regs.get? .x17 = some (c.a.q.finish.kill.free.next)) :
    ∃ u, Segment c.base c.caller t (linkNextEvents c) u ∧ At c p s u (c.base+616) ∧
      (view p u) = ((view p t).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  let m149 := t
  have l149 : Live c p s m149 149 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex149 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 149 m149) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 368
    rfl (put16 _ _)
  let m150 := advanceRegister c.base 149 m149 .x16 ((368#64))
  obtain ⟨h149,l150⟩ := l149.writeReg (j:=150) e .x16 ((368#64)) rfl (by decide) rfl ex149
  have r149 : Recorded c (event c.base 149) m149 m150 := h149.recorded rfl
  have p150_17 : m150.regs.get? .x17 = some (c.a.q.finish.kill.free.next) := by
    simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p150_16 : m150.regs.get? .x16 = some ((368#64)) := by
    simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex150 := ShellSize.RISCV64.execute_multiply (prepared c.base 150 m150) (.Regidx 17) (.Regidx 16) (.Regidx 17) _ _ _
    (reg17 _ _ ((prepare_read (by decide)).trans p150_17)) (reg16 _ _ ((prepare_read (by decide)).trans p150_16)) (put17 _ _)
  let m151 := advanceRegister c.base 150 m150 .x17 ((c.a.q.finish.kill.free.next * (368#64)))
  obtain ⟨h150,l151⟩ := l150.writeReg (j:=151) e .x17 ((c.a.q.finish.kill.free.next * (368#64))) rfl (by decide) rfl ex150
  have r150 : Recorded c (event c.base 150) m150 m151 := h150.recorded rfl
  have p151_17 : m151.regs.get? .x17 = some ((c.a.q.finish.kill.free.next * (368#64))) := by
    simp (disch := decide) only [m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p151_15 : m151.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) := by
    simp (disch := decide) only [m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex151 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 151 m151) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .ADD ((c.a.q.finish.kill.free.next * (368#64))) (word c.a.q.finish.kill.free.streams)
    (reg17 _ _ ((prepare_read (by decide)).trans p151_17)) (reg15 _ _ ((prepare_read (by decide)).trans p151_15)) (put17 _ _)
  let m152 := advanceRegister c.base 151 m151 .x17 (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams))
  obtain ⟨h151,l152⟩ := l151.writeReg (j:=152) e .x17 (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams)) rfl (by decide) rfl ex151
  have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
  have p152_17 : m152.regs.get? .x17 = some (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams)) := by
    simp (disch := decide) only [m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex152 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 152 m152) _ (.Regidx 17) (.Regidx 17) .ADDI (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams)) 120
    (reg17 _ _ ((prepare_read (by decide)).trans p152_17)) (put17 _ _)
  let m153 := advanceRegister c.base 152 m152 .x17 ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  obtain ⟨h152,l153⟩ := l152.writeReg (j:=153) e .x17 ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)) rfl (by decide) rfl ex152
  have r152 : Recorded c (event c.base 152) m152 m153 := h152.recorded rfl
  have p153_2 : m153.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m153,m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p153_17 : m153.regs.get? .x17 = some ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)) := by
    simp (disch := decide) only [m153,m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ok153 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m154 := storeAdvanced p c.base 153 m153 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  obtain ⟨h153,l154⟩ := l153.store (j:=154) (ptr:=c.frame) (a:=c.frame+112) (word:=(((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)) e
    (.Regidx 17) (.Regidx 2) 112 rfl ok153 (e.writeAligned _ ok153) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p153_2)) (reg17 _ _ ((prepare_read (by decide)).trans p153_17)) rfl
  have r153 : Recorded c (event c.base 153 (some (c.frame+112,8))) m153 m154 := by
    apply h153.recorded
    change event c.base 153 ((m153.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p153_2]; rfl
  have fr150 : Same c p s m150 := Same.advance h.frame c.base 149 .x16 ((368#64))
  have fr151 : Same c p s m151 := Same.advance fr150 c.base 150 .x17 ((c.a.q.finish.kill.free.next * (368#64)))
  have fr152 : Same c p s m152 := Same.advance fr151 c.base 151 .x17 (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams))
  have fr153 : Same c p s m153 := Same.advance fr152 c.base 152 .x17 ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  have fr154 : Same c p s m154 := store_frame e fr153 ok153
  have mem : view p m154 = ((view p t).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) := by
    simp only [m154,m153,m152,m151,m150,m149,kept_view,store_view e]
  have saved : Slots c s (view p m154) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)))
  refine ⟨m154,(r149 (r150 (r151 (r152 (r153 (.done _)))))),⟨⟨l154.stable,fr154,saved⟩,l154.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m154,m153,m152,m151,m150,m149,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]


end Libp2p.MplexFrame.RISCV64
