import Models.YamuxFrameRISCV64Events
import Proofs.YamuxFrameRISCV64Scratch
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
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
    (h : At c p s t (c.base+564))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit24 : ∀ y, covers (c.a.row+24) 8 y → covers c.a.state c.a.extent y)
    (val139 : (view p t).read64 (c.a.row+24) = c.a.q.finish.kill.reset.flags)
    (fit96 : ∀ y, covers (c.a.row+96) 8 y → covers c.a.state c.a.extent y)
    (val141 : (view p t).read64 (c.a.row+96) = c.a.q.finish.kill.free.tail)
    (fit104 : ∀ y, covers (c.a.row+104) 8 y → covers c.a.state c.a.extent y)
    (val143 : (view p t).read64 (c.a.row+104) = c.a.q.finish.kill.free.bytes)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val145 : (view p t).read64 (c.a.row) = x) :
    ∃ u, Segment c.base c.caller t (copyStreamEvents c) u ∧ At c p s u (c.base+612) ∧
      (view p u) = ((((((view p t).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  let m141 := t
  have l141 : Live c p s m141 141 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p141_13 : m141.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok141 : c.access (c.a.row+24) 8 := ⟨rfl,(.inr (.stateWord fit24))⟩
  have value141 : loadWord p m141 (c.a.row+24) = c.a.q.finish.kill.reset.flags := by
    rw [readView]
    simp only [m141,kept_view,store_view e]
    exact val139
  let m142 := advanceRegister c.base 141 m141 .x16 (c.a.q.finish.kill.reset.flags)
  obtain ⟨h141,l142⟩ := l141.load (j:=142) (ptr:=c.a.row) (a:=c.a.row+24) (word:=c.a.q.finish.kill.reset.flags) e
    (.Regidx 13) (.Regidx 16) 24 .x16 id rfl ok141 (e.readAligned _ _ ok141) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p141_13)) value141 put16 rfl (by decide) rfl
  have r141 : Recorded c (event c.base 141 (some (c.a.row+24,8))) m141 m142 := by
    apply h141.recorded
    change event c.base 141 ((m141.regs.get? .x13).map fun a => (a+24#64,8)) = _
    rw [p141_13]; rfl
  have p142_2 : m142.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p142_16 : m142.regs.get? .x16 = some (c.a.q.finish.kill.reset.flags) := by
    simp (disch := decide) only [m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok142 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m143 := storeAdvanced p c.base 142 m142 (c.frame+128) (c.a.q.finish.kill.reset.flags)
  obtain ⟨h142,l143⟩ := l142.store (j:=143) (ptr:=c.frame) (a:=c.frame+128) (word:=c.a.q.finish.kill.reset.flags) e
    (.Regidx 16) (.Regidx 2) 128 rfl ok142 (e.writeAligned _ ok142) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p142_2)) (reg16 _ _ ((prepare_read (by decide)).trans p142_16)) rfl
  have r142 : Recorded c (event c.base 142 (some (c.frame+128,8))) m142 m143 := by
    apply h142.recorded
    change event c.base 142 ((m142.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p142_2]; rfl
  have p143_13 : m143.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok143 : c.access (c.a.row+96) 8 := ⟨rfl,(.inr (.stateWord fit96))⟩
  have value143 : loadWord p m143 (c.a.row+96) = c.a.q.finish.kill.free.tail := by
    rw [readView]
    simp only [m143,m142,m141,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+96) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit96) hy)))]
    exact val141
  let m144 := advanceRegister c.base 143 m143 .x16 (c.a.q.finish.kill.free.tail)
  obtain ⟨h143,l144⟩ := l143.load (j:=144) (ptr:=c.a.row) (a:=c.a.row+96) (word:=c.a.q.finish.kill.free.tail) e
    (.Regidx 13) (.Regidx 16) 96 .x16 id rfl ok143 (e.readAligned _ _ ok143) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p143_13)) value143 put16 rfl (by decide) rfl
  have r143 : Recorded c (event c.base 143 (some (c.a.row+96,8))) m143 m144 := by
    apply h143.recorded
    change event c.base 143 ((m143.regs.get? .x13).map fun a => (a+96#64,8)) = _
    rw [p143_13]; rfl
  have p144_2 : m144.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p144_16 : m144.regs.get? .x16 = some (c.a.q.finish.kill.free.tail) := by
    simp (disch := decide) only [m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok144 : c.writable (c.frame+136) := (.inl ⟨136,by decide,by decide,by decide,rfl⟩)
  let m145 := storeAdvanced p c.base 144 m144 (c.frame+136) (c.a.q.finish.kill.free.tail)
  obtain ⟨h144,l145⟩ := l144.store (j:=145) (ptr:=c.frame) (a:=c.frame+136) (word:=c.a.q.finish.kill.free.tail) e
    (.Regidx 16) (.Regidx 2) 136 rfl ok144 (e.writeAligned _ ok144) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p144_2)) (reg16 _ _ ((prepare_read (by decide)).trans p144_16)) rfl
  have r144 : Recorded c (event c.base 144 (some (c.frame+136,8))) m144 m145 := by
    apply h144.recorded
    change event c.base 144 ((m144.regs.get? .x2).map fun a => (a+136#64,8)) = _
    rw [p144_2]; rfl
  have p145_13 : m145.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok145 : c.access (c.a.row+104) 8 := ⟨rfl,(.inr (.stateWord fit104))⟩
  have value145 : loadWord p m145 (c.a.row+104) = c.a.q.finish.kill.free.bytes := by
    rw [readView]
    simp only [m145,m144,m143,m142,m141,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy))), Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy)))]
    exact val143
  let m146 := advanceRegister c.base 145 m145 .x16 (c.a.q.finish.kill.free.bytes)
  obtain ⟨h145,l146⟩ := l145.load (j:=146) (ptr:=c.a.row) (a:=c.a.row+104) (word:=c.a.q.finish.kill.free.bytes) e
    (.Regidx 13) (.Regidx 16) 104 .x16 id rfl ok145 (e.readAligned _ _ ok145) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p145_13)) value145 put16 rfl (by decide) rfl
  have r145 : Recorded c (event c.base 145 (some (c.a.row+104,8))) m145 m146 := by
    apply h145.recorded
    change event c.base 145 ((m145.regs.get? .x13).map fun a => (a+104#64,8)) = _
    rw [p145_13]; rfl
  have p146_2 : m146.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p146_16 : m146.regs.get? .x16 = some (c.a.q.finish.kill.free.bytes) := by
    simp (disch := decide) only [m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok146 : c.writable (c.frame+144) := (.inl ⟨144,by decide,by decide,by decide,rfl⟩)
  let m147 := storeAdvanced p c.base 146 m146 (c.frame+144) (c.a.q.finish.kill.free.bytes)
  obtain ⟨h146,l147⟩ := l146.store (j:=147) (ptr:=c.frame) (a:=c.frame+144) (word:=c.a.q.finish.kill.free.bytes) e
    (.Regidx 16) (.Regidx 2) 144 rfl ok146 (e.writeAligned _ ok146) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p146_2)) (reg16 _ _ ((prepare_read (by decide)).trans p146_16)) rfl
  have r146 : Recorded c (event c.base 146 (some (c.frame+144,8))) m146 m147 := by
    apply h146.recorded
    change event c.base 146 ((m146.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p146_2]; rfl
  have p147_13 : m147.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok147 : c.access (c.a.row) 8 := ⟨rfl,(.inr (.stateWord fit0))⟩
  have value147 : loadWord p m147 (c.a.row) = x := by
    rw [readView]
    simp only [m147,m146,m145,m144,m143,m142,m141,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+144) (fun y hx hy => e.stackApart y (e.slot _ ⟨144,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy)))]
    exact val145
  let m148 := advanceRegister c.base 147 m147 .x16 (x)
  obtain ⟨h147,l148⟩ := l147.load (j:=148) (ptr:=c.a.row) (a:=c.a.row) (word:=x) e
    (.Regidx 13) (.Regidx 16) 0 .x16 id rfl ok147 (e.readAligned _ _ ok147) (by change c.a.row + 0#64 = _; simp)
    (reg13 _ _ ((prepare_read (by decide)).trans p147_13)) value147 put16 rfl (by decide) rfl
  have r147 : Recorded c (event c.base 147 (some (c.a.row,8))) m147 m148 := by
    apply h147.recorded
    change event c.base 147 ((m147.regs.get? .x13).map fun a => (a+0#64,8)) = _
    rw [p147_13]; simp
  have p148_16 : m148.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m148,m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex148 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 148 m148) _ (.Regidx 16) (.Regidx 16) .SLLI (x) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p148_16)) (put16 _ _)
  let m149 := advanceRegister c.base 148 m148 .x16 ((x <<< 32))
  obtain ⟨h148,l149⟩ := l148.writeReg (j:=149) e .x16 ((x <<< 32)) rfl (by decide) rfl ex148
  have r148 : Recorded c (event c.base 148) m148 m149 := h148.recorded rfl
  have p149_16 : m149.regs.get? .x16 = some ((x <<< 32)) := by
    simp (disch := decide) only [m149,m148,m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex149 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 149 m149) _ (.Regidx 16) (.Regidx 16) .SRLI ((x <<< 32)) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p149_16)) (put16 _ _)
  let m150 := advanceRegister c.base 149 m149 .x16 (((x <<< 32) >>> 32))
  obtain ⟨h149,l150⟩ := l149.writeReg (j:=150) e .x16 (((x <<< 32) >>> 32)) rfl (by decide) rfl ex149
  have r149 : Recorded c (event c.base 149) m149 m150 := h149.recorded rfl
  have p150_2 : m150.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p150_16 : m150.regs.get? .x16 = some (((x <<< 32) >>> 32)) := by
    simp (disch := decide) only [m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok150 : c.writable (c.frame+152) := (.inl ⟨152,by decide,by decide,by decide,rfl⟩)
  let m151 := storeAdvanced p c.base 150 m150 (c.frame+152) (((x <<< 32) >>> 32))
  obtain ⟨h150,l151⟩ := l150.store (j:=151) (ptr:=c.frame) (a:=c.frame+152) (word:=((x <<< 32) >>> 32)) e
    (.Regidx 16) (.Regidx 2) 152 rfl ok150 (e.writeAligned _ ok150) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p150_2)) (reg16 _ _ ((prepare_read (by decide)).trans p150_16)) rfl
  have r150 : Recorded c (event c.base 150 (some (c.frame+152,8))) m150 m151 := by
    apply h150.recorded
    change event c.base 150 ((m150.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p150_2]; rfl
  have ex151 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 151 m151) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 4095
    rfl (put16 _ _)
  let m152 := advanceRegister c.base 151 m151 .x16 ((-1#64))
  obtain ⟨h151,l152⟩ := l151.writeReg (j:=152) e .x16 ((-1#64)) rfl (by decide) rfl ex151
  have r151 : Recorded c (event c.base 151) m151 m152 := h151.recorded rfl
  have p152_2 : m152.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p152_16 : m152.regs.get? .x16 = some ((-1#64)) := by
    simp (disch := decide) only [m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok152 : c.writable (c.frame+192) := (.inl ⟨192,by decide,by decide,by decide,rfl⟩)
  let m153 := storeAdvanced p c.base 152 m152 (c.frame+192) ((-1#64))
  obtain ⟨h152,l153⟩ := l152.store (j:=153) (ptr:=c.frame) (a:=c.frame+192) (word:=(-1#64)) e
    (.Regidx 16) (.Regidx 2) 192 rfl ok152 (e.writeAligned _ ok152) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p152_2)) (reg16 _ _ ((prepare_read (by decide)).trans p152_16)) rfl
  have r152 : Recorded c (event c.base 152 (some (c.frame+192,8))) m152 m153 := by
    apply h152.recorded
    change event c.base 152 ((m152.regs.get? .x2).map fun a => (a+192#64,8)) = _
    rw [p152_2]; rfl
  have fr142 : Same c p s m142 := Same.advance h.frame c.base 141 .x16 (c.a.q.finish.kill.reset.flags)
  have fr143 : Same c p s m143 := store_frame e fr142 ok142
  have fr144 : Same c p s m144 := Same.advance fr143 c.base 143 .x16 (c.a.q.finish.kill.free.tail)
  have fr145 : Same c p s m145 := store_frame e fr144 ok144
  have fr146 : Same c p s m146 := Same.advance fr145 c.base 145 .x16 (c.a.q.finish.kill.free.bytes)
  have fr147 : Same c p s m147 := store_frame e fr146 ok146
  have fr148 : Same c p s m148 := Same.advance fr147 c.base 147 .x16 (x)
  have fr149 : Same c p s m149 := Same.advance fr148 c.base 148 .x16 ((x <<< 32))
  have fr150 : Same c p s m150 := Same.advance fr149 c.base 149 .x16 (((x <<< 32) >>> 32))
  have fr151 : Same c p s m151 := store_frame e fr150 ok150
  have fr152 : Same c p s m152 := Same.advance fr151 c.base 151 .x16 ((-1#64))
  have fr153 : Same c p s m153 := store_frame e fr152 ok152
  have mem : view p m153 = ((((((view p t).write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) := by
    simp only [m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,kept_view,store_view e]
  have saved : Slots c s (view p m153) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 128 (by decide) (by decide) (by decide) (c.a.q.finish.kill.reset.flags)) 136 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.tail)) 144 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.bytes)) 152 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 192 (by decide) (by decide) (by decide) ((-1#64)))
  refine ⟨m153,(r141 (r142 (r143 (r144 (r145 (r146 (r147 (r148 (r149 (r150 (r151 (r152 (.done _))))))))))))),⟨⟨l153.stable,fr153,saved⟩,l153.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m153,m152,m151,m150,m149,m148,m147,m146,m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem loadPrev (e : Boundary c p s)
    (h : At c p s t (c.base+612))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit120 : ∀ y, covers (c.a.row+120) 8 y → covers c.a.state c.a.extent y)
    (val151 : (view p t).read64 (c.a.row+120) = c.a.q.finish.kill.free.prev)
    (fit1312 : ∀ y, covers (c.a.state+1312) 8 y → covers c.a.state c.a.extent y)
    (val153 : (view p t).read64 (c.a.state+1312) = word c.a.q.finish.kill.free.streams) :
    ∃ u, Segment c.base c.caller t (loadPrevEvents c) u ∧ At c p s u (c.base+624) ∧
      (view p u) = ((view p t).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) ∧
      u.regs.get? .x17 = some (c.a.q.finish.kill.free.prev) := by
  let m153 := t
  have l153 : Live c p s m153 153 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p153_13 : m153.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m153,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok153 : c.access (c.a.row+120) 8 := ⟨rfl,(.inr (.stateWord fit120))⟩
  have value153 : loadWord p m153 (c.a.row+120) = c.a.q.finish.kill.free.prev := by
    rw [readView]
    simp only [m153,kept_view,store_view e]
    exact val151
  let m154 := advanceRegister c.base 153 m153 .x17 (c.a.q.finish.kill.free.prev)
  obtain ⟨h153,l154⟩ := l153.load (j:=154) (ptr:=c.a.row) (a:=c.a.row+120) (word:=c.a.q.finish.kill.free.prev) e
    (.Regidx 13) (.Regidx 17) 120 .x17 id rfl ok153 (e.readAligned _ _ ok153) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p153_13)) value153 put17 rfl (by decide) rfl
  have r153 : Recorded c (event c.base 153 (some (c.a.row+120,8))) m153 m154 := by
    apply h153.recorded
    change event c.base 153 ((m153.regs.get? .x13).map fun a => (a+120#64,8)) = _
    rw [p153_13]; rfl
  have p154_2 : m154.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m154,m153,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p154_17 : m154.regs.get? .x17 = some (c.a.q.finish.kill.free.prev) := by
    simp (disch := decide) only [m154,m153,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok154 : c.writable (c.frame+168) := (.inl ⟨168,by decide,by decide,by decide,rfl⟩)
  let m155 := storeAdvanced p c.base 154 m154 (c.frame+168) (c.a.q.finish.kill.free.prev)
  obtain ⟨h154,l155⟩ := l154.store (j:=155) (ptr:=c.frame) (a:=c.frame+168) (word:=c.a.q.finish.kill.free.prev) e
    (.Regidx 17) (.Regidx 2) 168 rfl ok154 (e.writeAligned _ ok154) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p154_2)) (reg17 _ _ ((prepare_read (by decide)).trans p154_17)) rfl
  have r154 : Recorded c (event c.base 154 (some (c.frame+168,8))) m154 m155 := by
    apply h154.recorded
    change event c.base 154 ((m154.regs.get? .x2).map fun a => (a+168#64,8)) = _
    rw [p154_2]; rfl
  have p155_10 : m155.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m155,m154,m153,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok155 : c.access (c.a.state+1312) 8 := ⟨rfl,(.inr (.stateWord fit1312))⟩
  have value155 : loadWord p m155 (c.a.state+1312) = word c.a.q.finish.kill.free.streams := by
    rw [readView]
    simp only [m155,m154,m153,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1312) hy)))]
    exact val153
  let m156 := advanceRegister c.base 155 m155 .x15 (word c.a.q.finish.kill.free.streams)
  obtain ⟨h155,l156⟩ := l155.load (j:=156) (ptr:=c.a.state) (a:=c.a.state+1312) (word:=word c.a.q.finish.kill.free.streams) e
    (.Regidx 10) (.Regidx 15) 1312 .x15 id rfl ok155 (e.readAligned _ _ ok155) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p155_10)) value155 put15 rfl (by decide) rfl
  have r155 : Recorded c (event c.base 155 (some (c.a.state+1312,8))) m155 m156 := by
    apply h155.recorded
    change event c.base 155 ((m155.regs.get? .x10).map fun a => (a+1312#64,8)) = _
    rw [p155_10]; rfl
  have fr154 : Same c p s m154 := Same.advance h.frame c.base 153 .x17 (c.a.q.finish.kill.free.prev)
  have fr155 : Same c p s m155 := store_frame e fr154 ok154
  have fr156 : Same c p s m156 := Same.advance fr155 c.base 155 .x15 (word c.a.q.finish.kill.free.streams)
  have mem : view p m156 = ((view p t).write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) := by
    simp only [m156,m155,m154,m153,kept_view,store_view e]
  have saved : Slots c s (view p m156) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.prev))
  refine ⟨m156,(r153 (r154 (r155 (.done _)))),⟨⟨l156.stable,fr156,saved⟩,l156.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m156,m155,m154,m153,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem linkPrev (e : Boundary c p s)
    (h : At c p s t (c.base+632))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in5 : t.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams))
    (in7 : t.regs.get? .x17 = some (c.a.q.finish.kill.free.prev)) :
    ∃ u, Segment c.base c.caller t (linkPrevEvents c) u ∧ At c p s u (c.base+652) ∧
      (view p u) = ((view p t).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) := by
  let m158 := t
  have l158 : Live c p s m158 158 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex158 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 158 m158) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 368
    rfl (put16 _ _)
  let m159 := advanceRegister c.base 158 m158 .x16 ((368#64))
  obtain ⟨h158,l159⟩ := l158.writeReg (j:=159) e .x16 ((368#64)) rfl (by decide) rfl ex158
  have r158 : Recorded c (event c.base 158) m158 m159 := h158.recorded rfl
  have p159_17 : m159.regs.get? .x17 = some (c.a.q.finish.kill.free.prev) := by
    simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p159_16 : m159.regs.get? .x16 = some ((368#64)) := by
    simp (disch := decide) only [m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex159 := ShellSize.RISCV64.execute_multiply (prepared c.base 159 m159) (.Regidx 17) (.Regidx 16) (.Regidx 17) _ _ _
    (reg17 _ _ ((prepare_read (by decide)).trans p159_17)) (reg16 _ _ ((prepare_read (by decide)).trans p159_16)) (put17 _ _)
  let m160 := advanceRegister c.base 159 m159 .x17 ((c.a.q.finish.kill.free.prev * (368#64)))
  obtain ⟨h159,l160⟩ := l159.writeReg (j:=160) e .x17 ((c.a.q.finish.kill.free.prev * (368#64))) rfl (by decide) rfl ex159
  have r159 : Recorded c (event c.base 159) m159 m160 := h159.recorded rfl
  have p160_17 : m160.regs.get? .x17 = some ((c.a.q.finish.kill.free.prev * (368#64))) := by
    simp (disch := decide) only [m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p160_15 : m160.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) := by
    simp (disch := decide) only [m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex160 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 160 m160) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .ADD ((c.a.q.finish.kill.free.prev * (368#64))) (word c.a.q.finish.kill.free.streams)
    (reg17 _ _ ((prepare_read (by decide)).trans p160_17)) (reg15 _ _ ((prepare_read (by decide)).trans p160_15)) (put17 _ _)
  let m161 := advanceRegister c.base 160 m160 .x17 (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams))
  obtain ⟨h160,l161⟩ := l160.writeReg (j:=161) e .x17 (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams)) rfl (by decide) rfl ex160
  have r160 : Recorded c (event c.base 160) m160 m161 := h160.recorded rfl
  have p161_17 : m161.regs.get? .x17 = some (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams)) := by
    simp (disch := decide) only [m161,m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex161 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 161 m161) _ (.Regidx 17) (.Regidx 17) .ADDI (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams)) 112
    (reg17 _ _ ((prepare_read (by decide)).trans p161_17)) (put17 _ _)
  let m162 := advanceRegister c.base 161 m161 .x17 ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  obtain ⟨h161,l162⟩ := l161.writeReg (j:=162) e .x17 ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)) rfl (by decide) rfl ex161
  have r161 : Recorded c (event c.base 161) m161 m162 := h161.recorded rfl
  have p162_2 : m162.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m162,m161,m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p162_17 : m162.regs.get? .x17 = some ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)) := by
    simp (disch := decide) only [m162,m161,m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ok162 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m163 := storeAdvanced p c.base 162 m162 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  obtain ⟨h162,l163⟩ := l162.store (j:=163) (ptr:=c.frame) (a:=c.frame+104) (word:=(((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)) e
    (.Regidx 17) (.Regidx 2) 104 rfl ok162 (e.writeAligned _ ok162) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p162_2)) (reg17 _ _ ((prepare_read (by decide)).trans p162_17)) rfl
  have r162 : Recorded c (event c.base 162 (some (c.frame+104,8))) m162 m163 := by
    apply h162.recorded
    change event c.base 162 ((m162.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p162_2]; rfl
  have fr159 : Same c p s m159 := Same.advance h.frame c.base 158 .x16 ((368#64))
  have fr160 : Same c p s m160 := Same.advance fr159 c.base 159 .x17 ((c.a.q.finish.kill.free.prev * (368#64)))
  have fr161 : Same c p s m161 := Same.advance fr160 c.base 160 .x17 (((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams))
  have fr162 : Same c p s m162 := Same.advance fr161 c.base 161 .x17 ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  have fr163 : Same c p s m163 := store_frame e fr162 ok162
  have mem : view p m163 = ((view p t).write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) := by
    simp only [m163,m162,m161,m160,m159,m158,kept_view,store_view e]
  have saved : Slots c s (view p m163) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)))
  refine ⟨m163,(r158 (r159 (r160 (r161 (r162 (.done _)))))),⟨⟨l163.stable,fr163,saved⟩,l163.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m163,m162,m161,m160,m159,m158,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]


theorem loadNext (e : Boundary c p s)
    (h : At c p s t (c.base+652))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in5 : t.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams))
    (fit112 : ∀ y, covers (c.a.row+112) 8 y → covers c.a.state c.a.extent y)
    (val161 : (view p t).read64 (c.a.row+112) = c.a.q.finish.kill.free.next) :
    ∃ u, Segment c.base c.caller t (loadNextEvents c) u ∧ At c p s u (c.base+668) ∧
      (view p u) = (((view p t).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) ∧
      u.regs.get? .x17 = some (c.a.q.finish.kill.free.next) := by
  let m163 := t
  have l163 : Live c p s m163 163 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p163_13 : m163.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok163 : c.access (c.a.row+112) 8 := ⟨rfl,(.inr (.stateWord fit112))⟩
  have value163 : loadWord p m163 (c.a.row+112) = c.a.q.finish.kill.free.next := by
    rw [readView]
    simp only [m163,kept_view,store_view e]
    exact val161
  let m164 := advanceRegister c.base 163 m163 .x17 (c.a.q.finish.kill.free.next)
  obtain ⟨h163,l164⟩ := l163.load (j:=164) (ptr:=c.a.row) (a:=c.a.row+112) (word:=c.a.q.finish.kill.free.next) e
    (.Regidx 13) (.Regidx 17) 112 .x17 id rfl ok163 (e.readAligned _ _ ok163) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p163_13)) value163 put17 rfl (by decide) rfl
  have r163 : Recorded c (event c.base 163 (some (c.a.row+112,8))) m163 m164 := by
    apply h163.recorded
    change event c.base 163 ((m163.regs.get? .x13).map fun a => (a+112#64,8)) = _
    rw [p163_13]; rfl
  have p164_2 : m164.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p164_17 : m164.regs.get? .x17 = some (c.a.q.finish.kill.free.next) := by
    simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok164 : c.writable (c.frame+160) := (.inl ⟨160,by decide,by decide,by decide,rfl⟩)
  let m165 := storeAdvanced p c.base 164 m164 (c.frame+160) (c.a.q.finish.kill.free.next)
  obtain ⟨h164,l165⟩ := l164.store (j:=165) (ptr:=c.frame) (a:=c.frame+160) (word:=c.a.q.finish.kill.free.next) e
    (.Regidx 17) (.Regidx 2) 160 rfl ok164 (e.writeAligned _ ok164) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p164_2)) (reg17 _ _ ((prepare_read (by decide)).trans p164_17)) rfl
  have r164 : Recorded c (event c.base 164 (some (c.frame+160,8))) m164 m165 := by
    apply h164.recorded
    change event c.base 164 ((m164.regs.get? .x2).map fun a => (a+160#64,8)) = _
    rw [p164_2]; rfl
  have ex165 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 165 m165) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same165 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same165] at ex165
  let m166 := advanceRegister c.base 165 m165 .x16 ((0#64))
  obtain ⟨h165,l166⟩ := l165.writeReg (j:=166) e .x16 ((0#64)) rfl (by decide) rfl ex165
  have r165 : Recorded c (event c.base 165) m165 m166 := h165.recorded rfl
  have p166_2 : m166.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have p166_16 : m166.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]
  have ok166 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m167 := storeAdvanced p c.base 166 m166 (c.frame+112) ((0#64))
  obtain ⟨h166,l167⟩ := l166.store (j:=167) (ptr:=c.frame) (a:=c.frame+112) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 112 rfl ok166 (e.writeAligned _ ok166) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p166_2)) (reg16 _ _ ((prepare_read (by decide)).trans p166_16)) rfl
  have r166 : Recorded c (event c.base 166 (some (c.frame+112,8))) m166 m167 := by
    apply h166.recorded
    change event c.base 166 ((m166.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p166_2]; rfl
  have fr164 : Same c p s m164 := Same.advance h.frame c.base 163 .x17 (c.a.q.finish.kill.free.next)
  have fr165 : Same c p s m165 := store_frame e fr164 ok164
  have fr166 : Same c p s m166 := Same.advance fr165 c.base 165 .x16 ((0#64))
  have fr167 : Same c p s m167 := store_frame e fr166 ok166
  have mem : view p m167 = (((view p t).write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) := by
    simp only [m167,m166,m165,m164,m163,kept_view,store_view e]
  have saved : Slots c s (view p m167) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 160 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m167,(r163 (r164 (r165 (r166 (.done _))))),⟨⟨l167.stable,fr167,saved⟩,l167.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m167,m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5]


theorem linkNext (e : Boundary c p s)
    (h : At c p s t (c.base+676))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in5 : t.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams))
    (in7 : t.regs.get? .x17 = some (c.a.q.finish.kill.free.next)) :
    ∃ u, Segment c.base c.caller t (linkNextEvents c) u ∧ At c p s u (c.base+696) ∧
      (view p u) = ((view p t).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  let m169 := t
  have l169 : Live c p s m169 169 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex169 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 169 m169) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 368
    rfl (put16 _ _)
  let m170 := advanceRegister c.base 169 m169 .x16 ((368#64))
  obtain ⟨h169,l170⟩ := l169.writeReg (j:=170) e .x16 ((368#64)) rfl (by decide) rfl ex169
  have r169 : Recorded c (event c.base 169) m169 m170 := h169.recorded rfl
  have p170_17 : m170.regs.get? .x17 = some (c.a.q.finish.kill.free.next) := by
    simp (disch := decide) only [m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p170_16 : m170.regs.get? .x16 = some ((368#64)) := by
    simp (disch := decide) only [m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex170 := ShellSize.RISCV64.execute_multiply (prepared c.base 170 m170) (.Regidx 17) (.Regidx 16) (.Regidx 17) _ _ _
    (reg17 _ _ ((prepare_read (by decide)).trans p170_17)) (reg16 _ _ ((prepare_read (by decide)).trans p170_16)) (put17 _ _)
  let m171 := advanceRegister c.base 170 m170 .x17 ((c.a.q.finish.kill.free.next * (368#64)))
  obtain ⟨h170,l171⟩ := l170.writeReg (j:=171) e .x17 ((c.a.q.finish.kill.free.next * (368#64))) rfl (by decide) rfl ex170
  have r170 : Recorded c (event c.base 170) m170 m171 := h170.recorded rfl
  have p171_17 : m171.regs.get? .x17 = some ((c.a.q.finish.kill.free.next * (368#64))) := by
    simp (disch := decide) only [m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p171_15 : m171.regs.get? .x15 = some (word c.a.q.finish.kill.free.streams) := by
    simp (disch := decide) only [m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex171 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 171 m171) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .ADD ((c.a.q.finish.kill.free.next * (368#64))) (word c.a.q.finish.kill.free.streams)
    (reg17 _ _ ((prepare_read (by decide)).trans p171_17)) (reg15 _ _ ((prepare_read (by decide)).trans p171_15)) (put17 _ _)
  let m172 := advanceRegister c.base 171 m171 .x17 (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams))
  obtain ⟨h171,l172⟩ := l171.writeReg (j:=172) e .x17 (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams)) rfl (by decide) rfl ex171
  have r171 : Recorded c (event c.base 171) m171 m172 := h171.recorded rfl
  have p172_17 : m172.regs.get? .x17 = some (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams)) := by
    simp (disch := decide) only [m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ex172 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 172 m172) _ (.Regidx 17) (.Regidx 17) .ADDI (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams)) 120
    (reg17 _ _ ((prepare_read (by decide)).trans p172_17)) (put17 _ _)
  let m173 := advanceRegister c.base 172 m172 .x17 ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  obtain ⟨h172,l173⟩ := l172.writeReg (j:=173) e .x17 ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)) rfl (by decide) rfl ex172
  have r172 : Recorded c (event c.base 172) m172 m173 := h172.recorded rfl
  have p173_2 : m173.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m173,m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have p173_17 : m173.regs.get? .x17 = some ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)) := by
    simp (disch := decide) only [m173,m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]
  have ok173 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m174 := storeAdvanced p c.base 173 m173 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  obtain ⟨h173,l174⟩ := l173.store (j:=174) (ptr:=c.frame) (a:=c.frame+112) (word:=(((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)) e
    (.Regidx 17) (.Regidx 2) 112 rfl ok173 (e.writeAligned _ ok173) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p173_2)) (reg17 _ _ ((prepare_read (by decide)).trans p173_17)) rfl
  have r173 : Recorded c (event c.base 173 (some (c.frame+112,8))) m173 m174 := by
    apply h173.recorded
    change event c.base 173 ((m173.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p173_2]; rfl
  have fr170 : Same c p s m170 := Same.advance h.frame c.base 169 .x16 ((368#64))
  have fr171 : Same c p s m171 := Same.advance fr170 c.base 170 .x17 ((c.a.q.finish.kill.free.next * (368#64)))
  have fr172 : Same c p s m172 := Same.advance fr171 c.base 171 .x17 (((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams))
  have fr173 : Same c p s m173 := Same.advance fr172 c.base 172 .x17 ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  have fr174 : Same c p s m174 := store_frame e fr173 ok173
  have mem : view p m174 = ((view p t).write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) := by
    simp only [m174,m173,m172,m171,m170,m169,kept_view,store_view e]
  have saved : Slots c s (view p m174) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)))
  refine ⟨m174,(r169 (r170 (r171 (r172 (r173 (.done _)))))),⟨⟨l174.stable,fr174,saved⟩,l174.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m174,m173,m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in5,in7]


end Libp2p.YamuxFrame.RISCV64
