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

theorem subscription (e : Boundary c p s)
    (h : At c p s t (c.base+448))
    (in4 : t.regs.get? .x14 = some (x))
    (fit114 : c.a.readWord (c.a.input))
    (val110 : (view p t).read64 (c.a.input) = word c.a.q.peer)
    (fit115 : c.a.readWord (c.a.state+1352))
    (val111 : (view p t).read64 (c.a.state+1352) = word c.a.q.entries.length)
    (fit119 : c.a.readWord (c.a.state+1360))
    (val115 : (view p t).read64 (c.a.state+1360) = word c.a.q.subscriptions) :
    ∃ u, Segment c.base c.caller t (subscriptionEvents c) u ∧ At c p s u (c.base+488) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)) := by
  let m112 := t
  have l112 : Live c p s m112 112 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p112_2 : m112.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok112 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value112 : loadWord p m112 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m112,kept_view,store_view e]
    exact h.saved.state
  let m113 := advanceRegister c.base 112 m112 .x10 (c.a.state)
  obtain ⟨h112,l113⟩ := l112.load (j:=113) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok112 (e.readAligned _ _ ok112) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p112_2)) value112 put10 rfl (by decide) rfl
  have r112 : Recorded c (event c.base 112 (some (c.frame+16,8))) m112 m113 := by
    apply h112.recorded
    change event c.base 112 ((m112.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p112_2]; rfl
  have p113_2 : m113.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok113 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value113 : loadWord p m113 (c.frame+24) = c.a.input := by
    rw [readView]
    simp only [m113,m112,kept_view,store_view e]
    exact h.saved.input
  let m114 := advanceRegister c.base 113 m113 .x11 (c.a.input)
  obtain ⟨h113,l114⟩ := l113.load (j:=114) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok113 (e.readAligned _ _ ok113) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p113_2)) value113 put11 rfl (by decide) rfl
  have r113 : Recorded c (event c.base 113 (some (c.frame+24,8))) m113 m114 := by
    apply h113.recorded
    change event c.base 113 ((m113.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p113_2]; rfl
  have p114_11 : m114.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok114 : c.access (c.a.input) 8 := ⟨rfl,(.inr fit114)⟩
  have value114 : loadWord p m114 (c.a.input) = word c.a.q.peer := by
    rw [readView]
    simp only [m114,m113,m112,kept_view,store_view e]
    exact val110
  let m115 := advanceRegister c.base 114 m114 .x15 (word c.a.q.peer)
  obtain ⟨h114,l115⟩ := l114.load (j:=115) (ptr:=c.a.input) (a:=c.a.input) (word:=word c.a.q.peer) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok114 (e.readAligned _ _ ok114) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p114_11)) value114 put15 rfl (by decide) rfl
  have r114 : Recorded c (event c.base 114 (some (c.a.input,8))) m114 m115 := by
    apply h114.recorded
    change event c.base 114 ((m114.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p114_11]; simp
  have p115_10 : m115.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok115 : c.access (c.a.state+1352) 8 := ⟨rfl,(.inr fit115)⟩
  have value115 : loadWord p m115 (c.a.state+1352) = word c.a.q.entries.length := by
    rw [readView]
    simp only [m115,m114,m113,m112,kept_view,store_view e]
    exact val111
  let m116 := advanceRegister c.base 115 m115 .x16 (word c.a.q.entries.length)
  obtain ⟨h115,l116⟩ := l115.load (j:=116) (ptr:=c.a.state) (a:=c.a.state+1352) (word:=word c.a.q.entries.length) e
    (.Regidx 10) (.Regidx 16) 1352 .x16 id rfl ok115 (e.readAligned _ _ ok115) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p115_10)) value115 put16 rfl (by decide) rfl
  have r115 : Recorded c (event c.base 115 (some (c.a.state+1352,8))) m115 m116 := by
    apply h115.recorded
    change event c.base 115 ((m115.regs.get? .x10).map fun a => (a+1352#64,8)) = _
    rw [p115_10]; rfl
  have p116_15 : m116.regs.get? .x15 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p116_16 : m116.regs.get? .x16 = some (word c.a.q.entries.length) := by
    simp (disch := decide) only [m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex116 := ShellSize.RISCV64.execute_multiply (prepared c.base 116 m116) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans p116_15)) (reg16 _ _ ((prepare_read (by decide)).trans p116_16)) (put15 _ _)
  let m117 := advanceRegister c.base 116 m116 .x15 ((word c.a.q.peer * word c.a.q.entries.length))
  obtain ⟨h116,l117⟩ := l116.writeReg (j:=117) e .x15 ((word c.a.q.peer * word c.a.q.entries.length)) rfl (by decide) rfl ex116
  have r116 : Recorded c (event c.base 116) m116 m117 := h116.recorded rfl
  have p117_15 : m117.regs.get? .x15 = some ((word c.a.q.peer * word c.a.q.entries.length)) := by
    simp (disch := decide) only [m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p117_14 : m117.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex117 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 117 m117) _ (.Regidx 15) (.Regidx 14) (.Regidx 15) .ADD ((word c.a.q.peer * word c.a.q.entries.length)) (x)
    (reg15 _ _ ((prepare_read (by decide)).trans p117_15)) (reg14 _ _ ((prepare_read (by decide)).trans p117_14)) (put15 _ _)
  let m118 := advanceRegister c.base 117 m117 .x15 (((word c.a.q.peer * word c.a.q.entries.length) + x))
  obtain ⟨h117,l118⟩ := l117.writeReg (j:=118) e .x15 (((word c.a.q.peer * word c.a.q.entries.length) + x)) rfl (by decide) rfl ex117
  have r117 : Recorded c (event c.base 117) m117 m118 := h117.recorded rfl
  have p118_15 : m118.regs.get? .x15 = some (((word c.a.q.peer * word c.a.q.entries.length) + x)) := by
    simp (disch := decide) only [m118,m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex118 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 118 m118) _ (.Regidx 15) (.Regidx 15) .SLLI (((word c.a.q.peer * word c.a.q.entries.length) + x)) 6
    (reg15 _ _ ((prepare_read (by decide)).trans p118_15)) (put15 _ _)
  let m119 := advanceRegister c.base 118 m118 .x15 ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6))
  obtain ⟨h118,l119⟩ := l118.writeReg (j:=119) e .x15 ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6)) rfl (by decide) rfl ex118
  have r118 : Recorded c (event c.base 118) m118 m119 := h118.recorded rfl
  have p119_10 : m119.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m119,m118,m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok119 : c.access (c.a.state+1360) 8 := ⟨rfl,(.inr fit119)⟩
  have value119 : loadWord p m119 (c.a.state+1360) = word c.a.q.subscriptions := by
    rw [readView]
    simp only [m119,m118,m117,m116,m115,m114,m113,m112,kept_view,store_view e]
    exact val115
  let m120 := advanceRegister c.base 119 m119 .x16 (word c.a.q.subscriptions)
  obtain ⟨h119,l120⟩ := l119.load (j:=120) (ptr:=c.a.state) (a:=c.a.state+1360) (word:=word c.a.q.subscriptions) e
    (.Regidx 10) (.Regidx 16) 1360 .x16 id rfl ok119 (e.readAligned _ _ ok119) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p119_10)) value119 put16 rfl (by decide) rfl
  have r119 : Recorded c (event c.base 119 (some (c.a.state+1360,8))) m119 m120 := by
    apply h119.recorded
    change event c.base 119 ((m119.regs.get? .x10).map fun a => (a+1360#64,8)) = _
    rw [p119_10]; rfl
  have p120_15 : m120.regs.get? .x15 = some ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6)) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p120_16 : m120.regs.get? .x16 = some (word c.a.q.subscriptions) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex120 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 120 m120) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .ADD ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6)) (word c.a.q.subscriptions)
    (reg15 _ _ ((prepare_read (by decide)).trans p120_15)) (reg16 _ _ ((prepare_read (by decide)).trans p120_16)) (put15 _ _)
  let m121 := advanceRegister c.base 120 m120 .x15 (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions))
  obtain ⟨h120,l121⟩ := l120.writeReg (j:=121) e .x15 (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions)) rfl (by decide) rfl ex120
  have r120 : Recorded c (event c.base 120) m120 m121 := h120.recorded rfl
  have p121_15 : m121.regs.get? .x15 = some (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions)) := by
    simp (disch := decide) only [m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p121_10 : m121.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex121 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 121 m121) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) .ADD (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions)) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p121_15)) (reg10 _ _ ((prepare_read (by decide)).trans p121_10)) (put15 _ _)
  let m122 := advanceRegister c.base 121 m121 .x15 ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))
  obtain ⟨h121,l122⟩ := l121.writeReg (j:=122) e .x15 ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)) rfl (by decide) rfl ex121
  have r121 : Recorded c (event c.base 121) m121 m122 := h121.recorded rfl
  have fr113 : Same c p s m113 := Same.advance h.frame c.base 112 .x10 (c.a.state)
  have fr114 : Same c p s m114 := Same.advance fr113 c.base 113 .x11 (c.a.input)
  have fr115 : Same c p s m115 := Same.advance fr114 c.base 114 .x15 (word c.a.q.peer)
  have fr116 : Same c p s m116 := Same.advance fr115 c.base 115 .x16 (word c.a.q.entries.length)
  have fr117 : Same c p s m117 := Same.advance fr116 c.base 116 .x15 ((word c.a.q.peer * word c.a.q.entries.length))
  have fr118 : Same c p s m118 := Same.advance fr117 c.base 117 .x15 (((word c.a.q.peer * word c.a.q.entries.length) + x))
  have fr119 : Same c p s m119 := Same.advance fr118 c.base 118 .x15 ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6))
  have fr120 : Same c p s m120 := Same.advance fr119 c.base 119 .x16 (word c.a.q.subscriptions)
  have fr121 : Same c p s m121 := Same.advance fr120 c.base 120 .x15 (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions))
  have fr122 : Same c p s m122 := Same.advance fr121 c.base 121 .x15 ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))
  have mem : view p m122 = (view p t) := by
    simp only [m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,kept_view,store_view e]
  have saved : Slots c s (view p m122) := by
    simp only [mem]
    exact h.saved
  refine ⟨m122,(r112 (r113 (r114 (r115 (r116 (r117 (r118 (r119 (r120 (r121 (.done _))))))))))),⟨⟨l122.stable,fr122,saved⟩,l122.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem saveFlags (e : Boundary c p s) (ix : Nat)
    (h : At c p s t (c.base+488))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (word ix))
    (in5 : t.regs.get? .x15 = some ((c.a.sub ix)))
    (fit122 : c.a.readWord ((c.a.sub ix)))
    (val118 : (view p t).read64 ((c.a.sub ix)) = c.a.q.peerFlags ix) :
    ∃ u, Segment c.base c.caller t (saveFlagsEvents c ix) u ∧ At c p s u (c.base+504) ∧
      (view p u) = ((view p t).write64 (c.frame+136) (((c.a.q.peerFlags ix >>> 3) &&& 3))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (word ix) := by
  let m122 := t
  have l122 : Live c p s m122 122 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p122_15 : m122.regs.get? .x15 = some ((c.a.sub ix)) := by
    simp (disch := decide) only [m122,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ok122 : c.access ((c.a.sub ix)) 8 := ⟨rfl,(.inr fit122)⟩
  have value122 : loadWord p m122 ((c.a.sub ix)) = c.a.q.peerFlags ix := by
    rw [readView]
    simp only [m122,kept_view,store_view e]
    exact val118
  let m123 := advanceRegister c.base 122 m122 .x16 (c.a.q.peerFlags ix)
  obtain ⟨h122,l123⟩ := l122.load (j:=123) (ptr:=(c.a.sub ix)) (a:=(c.a.sub ix)) (word:=c.a.q.peerFlags ix) e
    (.Regidx 15) (.Regidx 16) 0 .x16 id rfl ok122 (e.readAligned _ _ ok122) (by change (c.a.sub ix) + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p122_15)) value122 put16 rfl (by decide) rfl
  have r122 : Recorded c (event c.base 122 (some ((c.a.sub ix),8))) m122 m123 := by
    apply h122.recorded
    change event c.base 122 ((m122.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p122_15]; simp
  have p123_16 : m123.regs.get? .x16 = some (c.a.q.peerFlags ix) := by
    simp (disch := decide) only [m123,m122,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ex123 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 123 m123) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.peerFlags ix) 3
    (reg16 _ _ ((prepare_read (by decide)).trans p123_16)) (put16 _ _)
  let m124 := advanceRegister c.base 123 m123 .x16 ((c.a.q.peerFlags ix >>> 3))
  obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x16 ((c.a.q.peerFlags ix >>> 3)) rfl (by decide) rfl ex123
  have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
  have p124_16 : m124.regs.get? .x16 = some ((c.a.q.peerFlags ix >>> 3)) := by
    simp (disch := decide) only [m124,m123,m122,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ex124 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 124 m124) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.peerFlags ix >>> 3)) 3
    (reg16 _ _ ((prepare_read (by decide)).trans p124_16)) (put16 _ _)
  let m125 := advanceRegister c.base 124 m124 .x16 (((c.a.q.peerFlags ix >>> 3) &&& 3))
  obtain ⟨h124,l125⟩ := l124.writeReg (j:=125) e .x16 (((c.a.q.peerFlags ix >>> 3) &&& 3)) rfl (by decide) rfl ex124
  have r124 : Recorded c (event c.base 124) m124 m125 := h124.recorded rfl
  have p125_2 : m125.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m125,m124,m123,m122,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have p125_16 : m125.regs.get? .x16 = some (((c.a.q.peerFlags ix >>> 3) &&& 3)) := by
    simp (disch := decide) only [m125,m124,m123,m122,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ok125 : c.writable (c.frame+136) := (.inl ⟨136,by decide,by decide,by decide,rfl⟩)
  let m126 := storeAdvanced p c.base 125 m125 (c.frame+136) (((c.a.q.peerFlags ix >>> 3) &&& 3))
  obtain ⟨h125,l126⟩ := l125.store (j:=126) (ptr:=c.frame) (a:=c.frame+136) (word:=((c.a.q.peerFlags ix >>> 3) &&& 3)) e
    (.Regidx 16) (.Regidx 2) 136 rfl ok125 (e.writeAligned _ ok125) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p125_2)) (reg16 _ _ ((prepare_read (by decide)).trans p125_16)) rfl
  have r125 : Recorded c (event c.base 125 (some (c.frame+136,8))) m125 m126 := by
    apply h125.recorded
    change event c.base 125 ((m125.regs.get? .x2).map fun a => (a+136#64,8)) = _
    rw [p125_2]; rfl
  have fr123 : Same c p s m123 := Same.advance h.frame c.base 122 .x16 (c.a.q.peerFlags ix)
  have fr124 : Same c p s m124 := Same.advance fr123 c.base 123 .x16 ((c.a.q.peerFlags ix >>> 3))
  have fr125 : Same c p s m125 := Same.advance fr124 c.base 124 .x16 (((c.a.q.peerFlags ix >>> 3) &&& 3))
  have fr126 : Same c p s m126 := store_frame e fr125 ok125
  have mem : view p m126 = ((view p t).write64 (c.frame+136) (((c.a.q.peerFlags ix >>> 3) &&& 3))) := by
    simp only [m126,m125,m124,m123,m122,kept_view,store_view e]
  have saved : Slots c s (view p m126) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 136 (by decide) (by decide) (by decide) (((c.a.q.peerFlags ix >>> 3) &&& 3)))
  refine ⟨m126,(r122 (r123 (r124 (r125 (.done _))))),⟨⟨l126.stable,fr126,saved⟩,l126.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m126,m125,m124,m123,m122,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]


theorem topicRow (e : Boundary c p s)
    (h : At c p s t (c.base+504))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (x))
    (fit128 : c.a.readWord (c.a.state+1344))
    (val124 : (view p t).read64 (c.a.state+1344) = word c.a.q.table) :
    ∃ u, Segment c.base c.caller t (topicRowEvents c) u ∧ At c p s u (c.base+524) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((((x * (456#64)) + word c.a.q.table) + c.a.state)) := by
  let m126 := t
  have l126 : Live c p s m126 126 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex126 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 126 m126) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 456
    rfl (put17 _ _)
  let m127 := advanceRegister c.base 126 m126 .x17 ((456#64))
  obtain ⟨h126,l127⟩ := l126.writeReg (j:=127) e .x17 ((456#64)) rfl (by decide) rfl ex126
  have r126 : Recorded c (event c.base 126) m126 m127 := h126.recorded rfl
  have p127_14 : m127.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p127_17 : m127.regs.get? .x17 = some ((456#64)) := by
    simp (disch := decide) only [m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex127 := ShellSize.RISCV64.execute_multiply (prepared c.base 127 m127) (.Regidx 14) (.Regidx 17) (.Regidx 14) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans p127_14)) (reg17 _ _ ((prepare_read (by decide)).trans p127_17)) (put14 _ _)
  let m128 := advanceRegister c.base 127 m127 .x14 ((x * (456#64)))
  obtain ⟨h127,l128⟩ := l127.writeReg (j:=128) e .x14 ((x * (456#64))) rfl (by decide) rfl ex127
  have r127 : Recorded c (event c.base 127) m127 m128 := h127.recorded rfl
  have p128_10 : m128.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m128,m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok128 : c.access (c.a.state+1344) 8 := ⟨rfl,(.inr fit128)⟩
  have value128 : loadWord p m128 (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    simp only [m128,m127,m126,kept_view,store_view e]
    exact val124
  let m129 := advanceRegister c.base 128 m128 .x15 (word c.a.q.table)
  obtain ⟨h128,l129⟩ := l128.load (j:=129) (ptr:=c.a.state) (a:=c.a.state+1344) (word:=word c.a.q.table) e
    (.Regidx 10) (.Regidx 15) 1344 .x15 id rfl ok128 (e.readAligned _ _ ok128) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p128_10)) value128 put15 rfl (by decide) rfl
  have r128 : Recorded c (event c.base 128 (some (c.a.state+1344,8))) m128 m129 := by
    apply h128.recorded
    change event c.base 128 ((m128.regs.get? .x10).map fun a => (a+1344#64,8)) = _
    rw [p128_10]; rfl
  have p129_14 : m129.regs.get? .x14 = some ((x * (456#64))) := by
    simp (disch := decide) only [m129,m128,m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p129_15 : m129.regs.get? .x15 = some (word c.a.q.table) := by
    simp (disch := decide) only [m129,m128,m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex129 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 129 m129) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .ADD ((x * (456#64))) (word c.a.q.table)
    (reg14 _ _ ((prepare_read (by decide)).trans p129_14)) (reg15 _ _ ((prepare_read (by decide)).trans p129_15)) (put14 _ _)
  let m130 := advanceRegister c.base 129 m129 .x14 (((x * (456#64)) + word c.a.q.table))
  obtain ⟨h129,l130⟩ := l129.writeReg (j:=130) e .x14 (((x * (456#64)) + word c.a.q.table)) rfl (by decide) rfl ex129
  have r129 : Recorded c (event c.base 129) m129 m130 := h129.recorded rfl
  have p130_14 : m130.regs.get? .x14 = some (((x * (456#64)) + word c.a.q.table)) := by
    simp (disch := decide) only [m130,m129,m128,m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p130_10 : m130.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m130,m129,m128,m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex130 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 130 m130) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (((x * (456#64)) + word c.a.q.table)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p130_14)) (reg10 _ _ ((prepare_read (by decide)).trans p130_10)) (put14 _ _)
  let m131 := advanceRegister c.base 130 m130 .x14 ((((x * (456#64)) + word c.a.q.table) + c.a.state))
  obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x14 ((((x * (456#64)) + word c.a.q.table) + c.a.state)) rfl (by decide) rfl ex130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have fr127 : Same c p s m127 := Same.advance h.frame c.base 126 .x17 ((456#64))
  have fr128 : Same c p s m128 := Same.advance fr127 c.base 127 .x14 ((x * (456#64)))
  have fr129 : Same c p s m129 := Same.advance fr128 c.base 128 .x15 (word c.a.q.table)
  have fr130 : Same c p s m130 := Same.advance fr129 c.base 129 .x14 (((x * (456#64)) + word c.a.q.table))
  have fr131 : Same c p s m131 := Same.advance fr130 c.base 130 .x14 ((((x * (456#64)) + word c.a.q.table) + c.a.state))
  have mem : view p m131 = (view p t) := by
    simp only [m131,m130,m129,m128,m127,m126,kept_view,store_view e]
  have saved : Slots c s (view p m131) := by
    simp only [mem]
    exact h.saved
  refine ⟨m131,(r126 (r127 (r128 (r129 (r130 (.done _)))))),⟨⟨l131.stable,fr131,saved⟩,l131.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m131,m130,m129,m128,m127,m126,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]


theorem topicMask (e : Boundary c p s) (ix : Nat)
    (h : At c p s t (c.base+524))
    (in4 : t.regs.get? .x14 = some ((c.a.topic ix)))
    (fit131 : c.a.readWord ((c.a.topic ix)+8))
    (val127 : (view p t).read64 ((c.a.topic ix)+8) = c.a.q.topicFlags ix) :
    ∃ u, Segment c.base c.caller t (topicMaskEvents c ix) u ∧ At c p s u (c.base+532) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x15 = some ((c.a.q.topicFlags ix &&& 4)) := by
  let m131 := t
  have l131 : Live c p s m131 131 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p131_14 : m131.regs.get? .x14 = some ((c.a.topic ix)) := by
    simp (disch := decide) only [m131,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok131 : c.access ((c.a.topic ix)+8) 8 := ⟨rfl,(.inr fit131)⟩
  have value131 : loadWord p m131 ((c.a.topic ix)+8) = c.a.q.topicFlags ix := by
    rw [readView]
    simp only [m131,kept_view,store_view e]
    exact val127
  let m132 := advanceRegister c.base 131 m131 .x15 (c.a.q.topicFlags ix)
  obtain ⟨h131,l132⟩ := l131.load (j:=132) (ptr:=(c.a.topic ix)) (a:=(c.a.topic ix)+8) (word:=c.a.q.topicFlags ix) e
    (.Regidx 14) (.Regidx 15) 8 .x15 id rfl ok131 (e.readAligned _ _ ok131) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p131_14)) value131 put15 rfl (by decide) rfl
  have r131 : Recorded c (event c.base 131 (some ((c.a.topic ix)+8,8))) m131 m132 := by
    apply h131.recorded
    change event c.base 131 ((m131.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p131_14]; rfl
  have p132_15 : m132.regs.get? .x15 = some (c.a.q.topicFlags ix) := by
    simp (disch := decide) only [m132,m131,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex132 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 132 m132) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.topicFlags ix) 4
    (reg15 _ _ ((prepare_read (by decide)).trans p132_15)) (put15 _ _)
  let m133 := advanceRegister c.base 132 m132 .x15 ((c.a.q.topicFlags ix &&& 4))
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x15 ((c.a.q.topicFlags ix &&& 4)) rfl (by decide) rfl ex132
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have fr132 : Same c p s m132 := Same.advance h.frame c.base 131 .x15 (c.a.q.topicFlags ix)
  have fr133 : Same c p s m133 := Same.advance fr132 c.base 132 .x15 ((c.a.q.topicFlags ix &&& 4))
  have mem : view p m133 = (view p t) := by
    simp only [m133,m132,m131,kept_view,store_view e]
  have saved : Slots c s (view p m133) := by
    simp only [mem]
    exact h.saved
  refine ⟨m133,(r131 (r132 (.done _))),⟨⟨l133.stable,fr133,saved⟩,l133.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m133,m132,m131,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem discard (e : Boundary c p s)
    (h : At c p s t (c.base+536)) :
    ∃ u, Segment c.base c.caller t (discardEvents c) u ∧ At c p s u (c.base+544) ∧
      (view p u) = ((view p t).write64 (c.frame+96) ((0#64))) := by
  let m134 := t
  have l134 : Live c p s m134 134 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex134 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 134 m134) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same134 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same134] at ex134
  let m135 := advanceRegister c.base 134 m134 .x16 ((0#64))
  obtain ⟨h134,l135⟩ := l134.writeReg (j:=135) e .x16 ((0#64)) rfl (by decide) rfl ex134
  have r134 : Recorded c (event c.base 134) m134 m135 := h134.recorded rfl
  have p135_2 : m135.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m135,m134,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p135_16 : m135.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m135,m134,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok135 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m136 := storeAdvanced p c.base 135 m135 (c.frame+96) ((0#64))
  obtain ⟨h135,l136⟩ := l135.store (j:=136) (ptr:=c.frame) (a:=c.frame+96) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 96 rfl ok135 (e.writeAligned _ ok135) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p135_2)) (reg16 _ _ ((prepare_read (by decide)).trans p135_16)) rfl
  have r135 : Recorded c (event c.base 135 (some (c.frame+96,8))) m135 m136 := by
    apply h135.recorded
    change event c.base 135 ((m135.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p135_2]; rfl
  have fr135 : Same c p s m135 := Same.advance h.frame c.base 134 .x16 ((0#64))
  have fr136 : Same c p s m136 := store_frame e fr135 ok135
  have mem : view p m136 = ((view p t).write64 (c.frame+96) ((0#64))) := by
    simp only [m136,m135,m134,kept_view,store_view e]
  have saved : Slots c s (view p m136) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m136,(r134 (r135 (.done _))),⟨⟨l136.stable,fr136,saved⟩,l136.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m136,m135,m134,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem remaining (e : Boundary c p s)
    (h : At c p s t (c.base+544))
    (val134 : (view p t).read64 (c.frame+112) = x)
    (val135 : (view p t).read64 (c.frame+96) = y) :
    ∃ u, Segment c.base c.caller t (remainingEvents c) u ∧ At c p s u (c.base+556) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some ((x ||| y)) := by
  let m136 := t
  have l136 : Live c p s m136 136 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p136_2 : m136.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok136 : c.access (c.frame+112) 8 := ⟨rfl,(.inl ⟨112,by decide,by decide,by decide,rfl⟩)⟩
  have value136 : loadWord p m136 (c.frame+112) = x := by
    rw [readView]
    simp only [m136,kept_view,store_view e]
    exact val134
  let m137 := advanceRegister c.base 136 m136 .x14 (x)
  obtain ⟨h136,l137⟩ := l136.load (j:=137) (ptr:=c.frame) (a:=c.frame+112) (word:=x) e
    (.Regidx 2) (.Regidx 14) 112 .x14 id rfl ok136 (e.readAligned _ _ ok136) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p136_2)) value136 put14 rfl (by decide) rfl
  have r136 : Recorded c (event c.base 136 (some (c.frame+112,8))) m136 m137 := by
    apply h136.recorded
    change event c.base 136 ((m136.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p136_2]; rfl
  have p137_2 : m137.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok137 : c.access (c.frame+96) 8 := ⟨rfl,(.inl ⟨96,by decide,by decide,by decide,rfl⟩)⟩
  have value137 : loadWord p m137 (c.frame+96) = y := by
    rw [readView]
    simp only [m137,m136,kept_view,store_view e]
    exact val135
  let m138 := advanceRegister c.base 137 m137 .x15 (y)
  obtain ⟨h137,l138⟩ := l137.load (j:=138) (ptr:=c.frame) (a:=c.frame+96) (word:=y) e
    (.Regidx 2) (.Regidx 15) 96 .x15 id rfl ok137 (e.readAligned _ _ ok137) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p137_2)) value137 put15 rfl (by decide) rfl
  have r137 : Recorded c (event c.base 137 (some (c.frame+96,8))) m137 m138 := by
    apply h137.recorded
    change event c.base 137 ((m137.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p137_2]; rfl
  have p138_14 : m138.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m138,m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p138_15 : m138.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m138,m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex138 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 138 m138) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .OR (x) (y)
    (reg14 _ _ ((prepare_read (by decide)).trans p138_14)) (reg15 _ _ ((prepare_read (by decide)).trans p138_15)) (put14 _ _)
  let m139 := advanceRegister c.base 138 m138 .x14 ((x ||| y))
  obtain ⟨h138,l139⟩ := l138.writeReg (j:=139) e .x14 ((x ||| y)) rfl (by decide) rfl ex138
  have r138 : Recorded c (event c.base 138) m138 m139 := h138.recorded rfl
  have fr137 : Same c p s m137 := Same.advance h.frame c.base 136 .x14 (x)
  have fr138 : Same c p s m138 := Same.advance fr137 c.base 137 .x15 (y)
  have fr139 : Same c p s m139 := Same.advance fr138 c.base 138 .x14 ((x ||| y))
  have mem : view p m139 = (view p t) := by
    simp only [m139,m138,m137,m136,kept_view,store_view e]
  have saved : Slots c s (view p m139) := by
    simp only [mem]
    exact h.saved
  refine ⟨m139,(r136 (r137 (r138 (.done _)))),⟨⟨l139.stable,fr139,saved⟩,l139.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m139,m138,m137,m136,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcPartial.RISCV64
