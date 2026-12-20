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

theorem getKind (e : Boundary c p s)
    (h : At c p s t (c.base+696))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit32 : ∀ y, covers (c.a.row+32) 8 y → covers c.a.state c.a.extent y)
    (val174 : (view p t).read64 (c.a.row+32) = c.a.q.finish.kill.free.kind) :
    ∃ u, Segment c.base c.caller t (getKindEvents c) u ∧ At c p s u (c.base+712) ∧
      (view p u) = ((view p t).write64 (c.frame+120) ((0#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x16 = some ((c.a.q.finish.kill.free.kind - 1)) := by
  let m174 := t
  have l174 : Live c p s m174 174 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex174 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 174 m174) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same174 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same174] at ex174
  let m175 := advanceRegister c.base 174 m174 .x16 ((0#64))
  obtain ⟨h174,l175⟩ := l174.writeReg (j:=175) e .x16 ((0#64)) rfl (by decide) rfl ex174
  have r174 : Recorded c (event c.base 174) m174 m175 := h174.recorded rfl
  have p175_2 : m175.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p175_16 : m175.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok175 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m176 := storeAdvanced p c.base 175 m175 (c.frame+120) ((0#64))
  obtain ⟨h175,l176⟩ := l175.store (j:=176) (ptr:=c.frame) (a:=c.frame+120) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok175 (e.writeAligned _ ok175) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p175_2)) (reg16 _ _ ((prepare_read (by decide)).trans p175_16)) rfl
  have r175 : Recorded c (event c.base 175 (some (c.frame+120,8))) m175 m176 := by
    apply h175.recorded
    change event c.base 175 ((m175.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p175_2]; rfl
  have p176_13 : m176.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m176,m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok176 : c.access (c.a.row+32) 8 := ⟨rfl,(.inr (.stateWord fit32))⟩
  have value176 : loadWord p m176 (c.a.row+32) = c.a.q.finish.kill.free.kind := by
    rw [readView]
    simp only [m176,m175,m174,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+32) (keepStore _ _ (p:=c.frame+120) (fun y hx hy => e.stackApart y (e.slot _ ⟨120,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit32) hy)))]
    exact val174
  let m177 := advanceRegister c.base 176 m176 .x16 (c.a.q.finish.kill.free.kind)
  obtain ⟨h176,l177⟩ := l176.load (j:=177) (ptr:=c.a.row) (a:=c.a.row+32) (word:=c.a.q.finish.kill.free.kind) e
    (.Regidx 13) (.Regidx 16) 32 .x16 id rfl ok176 (e.readAligned _ _ ok176) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p176_13)) value176 put16 rfl (by decide) rfl
  have r176 : Recorded c (event c.base 176 (some (c.a.row+32,8))) m176 m177 := by
    apply h176.recorded
    change event c.base 176 ((m176.regs.get? .x13).map fun a => (a+32#64,8)) = _
    rw [p176_13]; rfl
  have p177_16 : m177.regs.get? .x16 = some (c.a.q.finish.kill.free.kind) := by
    simp (disch := decide) only [m177,m176,m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex177 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 177 m177) _ (.Regidx 16) (.Regidx 16) .ADDI (c.a.q.finish.kill.free.kind) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p177_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex177
  let m178 := advanceRegister c.base 177 m177 .x16 ((c.a.q.finish.kill.free.kind - 1))
  obtain ⟨h177,l178⟩ := l177.writeReg (j:=178) e .x16 ((c.a.q.finish.kill.free.kind - 1)) rfl (by decide) rfl ex177
  have r177 : Recorded c (event c.base 177) m177 m178 := h177.recorded rfl
  have fr175 : Same c p s m175 := Same.advance h.frame c.base 174 .x16 ((0#64))
  have fr176 : Same c p s m176 := store_frame e fr175 ok175
  have fr177 : Same c p s m177 := Same.advance fr176 c.base 176 .x16 (c.a.q.finish.kill.free.kind)
  have fr178 : Same c p s m178 := Same.advance fr177 c.base 177 .x16 ((c.a.q.finish.kill.free.kind - 1))
  have mem : view p m178 = ((view p t).write64 (c.frame+120) ((0#64))) := by
    simp only [m178,m177,m176,m175,m174,kept_view,store_view e]
  have saved : Slots c s (view p m178) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m178,(r174 (r175 (r176 (r177 (.done _))))),⟨⟨l178.stable,fr178,saved⟩,l178.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m178,m177,m176,m175,m174,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem getPeer (e : Boundary c p s)
    (h : At c p s t (c.base+720))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit56 : ∀ y, covers (c.a.row+56) 8 y → covers c.a.state c.a.extent y)
    (val177 : (view p t).read64 (c.a.row+56) = c.a.q.finish.kill.free.peer) :
    ∃ u, Segment c.base c.caller t (getPeerEvents c) u ∧ At c p s u (c.base+724) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (c.a.q.finish.kill.free.peer) := by
  let m180 := t
  have l180 : Live c p s m180 180 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p180_13 : m180.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m180,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok180 : c.access (c.a.row+56) 8 := ⟨rfl,(.inr (.stateWord fit56))⟩
  have value180 : loadWord p m180 (c.a.row+56) = c.a.q.finish.kill.free.peer := by
    rw [readView]
    simp only [m180,kept_view,store_view e]
    exact val177
  let m181 := advanceRegister c.base 180 m180 .x16 (c.a.q.finish.kill.free.peer)
  obtain ⟨h180,l181⟩ := l180.load (j:=181) (ptr:=c.a.row) (a:=c.a.row+56) (word:=c.a.q.finish.kill.free.peer) e
    (.Regidx 13) (.Regidx 16) 56 .x16 id rfl ok180 (e.readAligned _ _ ok180) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p180_13)) value180 put16 rfl (by decide) rfl
  have r180 : Recorded c (event c.base 180 (some (c.a.row+56,8))) m180 m181 := by
    apply h180.recorded
    change event c.base 180 ((m180.regs.get? .x13).map fun a => (a+56#64,8)) = _
    rw [p180_13]; rfl
  have fr181 : Same c p s m181 := Same.advance h.frame c.base 180 .x16 (c.a.q.finish.kill.free.peer)
  have mem : view p m181 = (view p t) := by
    simp only [m181,m180,kept_view,store_view e]
  have saved : Slots c s (view p m181) := by
    simp only [mem]
    exact h.saved
  refine ⟨m181,(r180 (.done _)),⟨⟨l181.stable,fr181,saved⟩,l181.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m181,m180,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem locatePeer (e : Boundary c p s)
    (h : At c p s t (c.base+732))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (c.a.q.finish.kill.free.peer))
    (fit1328 : ∀ y, covers (c.a.state+1328) 8 y → covers c.a.state c.a.extent y)
    (val181 : (view p t).read64 (c.a.state+1328) = word c.a.q.finish.kill.free.peers) :
    ∃ u, Segment c.base c.caller t (locatePeerEvents c) u ∧ At c p s u (c.base+756) ∧
      (view p u) = ((view p t).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (c.a.gossip) := by
  have addr : (c.a.q.finish.kill.free.peer * 184#64 + word c.a.q.finish.kill.free.peers) + c.a.state = c.a.gossip := BitVec.add_comm _ _
  let m183 := t
  have l183 : Live c p s m183 183 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex183 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 183 m183) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 184
    rfl (put17 _ _)
  let m184 := advanceRegister c.base 183 m183 .x17 ((184#64))
  obtain ⟨h183,l184⟩ := l183.writeReg (j:=184) e .x17 ((184#64)) rfl (by decide) rfl ex183
  have r183 : Recorded c (event c.base 183) m183 m184 := h183.recorded rfl
  have p184_16 : m184.regs.get? .x16 = some (c.a.q.finish.kill.free.peer) := by
    simp (disch := decide) only [m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p184_17 : m184.regs.get? .x17 = some ((184#64)) := by
    simp (disch := decide) only [m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex184 := ShellSize.RISCV64.execute_multiply (prepared c.base 184 m184) (.Regidx 16) (.Regidx 17) (.Regidx 16) _ _ _
    (reg16 _ _ ((prepare_read (by decide)).trans p184_16)) (reg17 _ _ ((prepare_read (by decide)).trans p184_17)) (put16 _ _)
  let m185 := advanceRegister c.base 184 m184 .x16 ((c.a.q.finish.kill.free.peer * (184#64)))
  obtain ⟨h184,l185⟩ := l184.writeReg (j:=185) e .x16 ((c.a.q.finish.kill.free.peer * (184#64))) rfl (by decide) rfl ex184
  have r184 : Recorded c (event c.base 184) m184 m185 := h184.recorded rfl
  have p185_10 : m185.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok185 : c.access (c.a.state+1328) 8 := ⟨rfl,(.inr (.stateWord fit1328))⟩
  have value185 : loadWord p m185 (c.a.state+1328) = word c.a.q.finish.kill.free.peers := by
    rw [readView]
    simp only [m185,m184,m183,kept_view,store_view e]
    exact val181
  let m186 := advanceRegister c.base 185 m185 .x17 (word c.a.q.finish.kill.free.peers)
  obtain ⟨h185,l186⟩ := l185.load (j:=186) (ptr:=c.a.state) (a:=c.a.state+1328) (word:=word c.a.q.finish.kill.free.peers) e
    (.Regidx 10) (.Regidx 17) 1328 .x17 id rfl ok185 (e.readAligned _ _ ok185) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p185_10)) value185 put17 rfl (by decide) rfl
  have r185 : Recorded c (event c.base 185 (some (c.a.state+1328,8))) m185 m186 := by
    apply h185.recorded
    change event c.base 185 ((m185.regs.get? .x10).map fun a => (a+1328#64,8)) = _
    rw [p185_10]; rfl
  have p186_16 : m186.regs.get? .x16 = some ((c.a.q.finish.kill.free.peer * (184#64))) := by
    simp (disch := decide) only [m186,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p186_17 : m186.regs.get? .x17 = some (word c.a.q.finish.kill.free.peers) := by
    simp (disch := decide) only [m186,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex186 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 186 m186) _ (.Regidx 16) (.Regidx 17) (.Regidx 16) .ADD ((c.a.q.finish.kill.free.peer * (184#64))) (word c.a.q.finish.kill.free.peers)
    (reg16 _ _ ((prepare_read (by decide)).trans p186_16)) (reg17 _ _ ((prepare_read (by decide)).trans p186_17)) (put16 _ _)
  let m187 := advanceRegister c.base 186 m186 .x16 (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  obtain ⟨h186,l187⟩ := l186.writeReg (j:=187) e .x16 (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) rfl (by decide) rfl ex186
  have r186 : Recorded c (event c.base 186) m186 m187 := h186.recorded rfl
  have p187_2 : m187.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m187,m186,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p187_16 : m187.regs.get? .x16 = some (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) := by
    simp (disch := decide) only [m187,m186,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok187 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m188 := storeAdvanced p c.base 187 m187 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  obtain ⟨h187,l188⟩ := l187.store (j:=188) (ptr:=c.frame) (a:=c.frame+120) (word:=((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok187 (e.writeAligned _ ok187) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p187_2)) (reg16 _ _ ((prepare_read (by decide)).trans p187_16)) rfl
  have r187 : Recorded c (event c.base 187 (some (c.frame+120,8))) m187 m188 := by
    apply h187.recorded
    change event c.base 187 ((m187.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p187_2]; rfl
  have p188_16 : m188.regs.get? .x16 = some (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) := by
    simp (disch := decide) only [m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p188_10 : m188.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex188 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 188 m188) _ (.Regidx 16) (.Regidx 10) (.Regidx 16) .ADD (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) (c.a.state)
    (reg16 _ _ ((prepare_read (by decide)).trans p188_16)) (reg10 _ _ ((prepare_read (by decide)).trans p188_10)) (put16 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex188
  let m189 := advanceRegister c.base 188 m188 .x16 (c.a.gossip)
  obtain ⟨h188,l189⟩ := l188.writeReg (j:=189) e .x16 (c.a.gossip) rfl (by decide) rfl ex188
  have r188 : Recorded c (event c.base 188) m188 m189 := h188.recorded rfl
  have fr184 : Same c p s m184 := Same.advance h.frame c.base 183 .x17 ((184#64))
  have fr185 : Same c p s m185 := Same.advance fr184 c.base 184 .x16 ((c.a.q.finish.kill.free.peer * (184#64)))
  have fr186 : Same c p s m186 := Same.advance fr185 c.base 185 .x17 (word c.a.q.finish.kill.free.peers)
  have fr187 : Same c p s m187 := Same.advance fr186 c.base 186 .x16 (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  have fr188 : Same c p s m188 := store_frame e fr187 ok187
  have fr189 : Same c p s m189 := Same.advance fr188 c.base 188 .x16 (c.a.gossip)
  have mem : view p m189 = ((view p t).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) := by
    simp only [m189,m188,m187,m186,m185,m184,m183,kept_view,store_view e]
  have saved : Slots c s (view p m189) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)))
  refine ⟨m189,(r183 (r184 (r185 (r186 (r187 (r188 (.done _))))))),⟨⟨l189.stable,fr189,saved⟩,l189.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]


theorem copyPeer (e : Boundary c p s)
    (h : At c p s t (c.base+756))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (c.a.gossip))
    (fit80 : ∀ y, covers (c.a.gossip+80) 8 y → covers c.a.state c.a.extent y)
    (val185 : (view p t).read64 (c.a.gossip+80) = c.a.q.finish.kill.free.outbound)
    (fit88 : ∀ y, covers (c.a.gossip+88) 8 y → covers c.a.state c.a.extent y)
    (val187 : (view p t).read64 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound)
    (fit72 : ∀ y, covers (c.a.gossip+72) 8 y → covers c.a.state c.a.extent y)
    (val189 : (view p t).read64 (c.a.gossip+72) = c.a.q.finish.kill.free.flags) :
    ∃ u, Segment c.base c.caller t (copyPeerEvents c) u ∧ At c p s u (c.base+780) ∧
      (view p u) = ((((view p t).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) ∧
      u.regs.get? .x10 = some (c.a.state) := by
  let m189 := t
  have l189 : Live c p s m189 189 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p189_16 : m189.regs.get? .x16 = some (c.a.gossip) := by
    simp (disch := decide) only [m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok189 : c.access (c.a.gossip+80) 8 := ⟨rfl,(.inr (.stateWord fit80))⟩
  have value189 : loadWord p m189 (c.a.gossip+80) = c.a.q.finish.kill.free.outbound := by
    rw [readView]
    simp only [m189,kept_view,store_view e]
    exact val185
  let m190 := advanceRegister c.base 189 m189 .x17 (c.a.q.finish.kill.free.outbound)
  obtain ⟨h189,l190⟩ := l189.load (j:=190) (ptr:=c.a.gossip) (a:=c.a.gossip+80) (word:=c.a.q.finish.kill.free.outbound) e
    (.Regidx 16) (.Regidx 17) 80 .x17 id rfl ok189 (e.readAligned _ _ ok189) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p189_16)) value189 put17 rfl (by decide) rfl
  have r189 : Recorded c (event c.base 189 (some (c.a.gossip+80,8))) m189 m190 := by
    apply h189.recorded
    change event c.base 189 ((m189.regs.get? .x16).map fun a => (a+80#64,8)) = _
    rw [p189_16]; rfl
  have p190_2 : m190.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p190_17 : m190.regs.get? .x17 = some (c.a.q.finish.kill.free.outbound) := by
    simp (disch := decide) only [m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok190 : c.writable (c.frame+200) := (.inl ⟨200,by decide,by decide,by decide,rfl⟩)
  let m191 := storeAdvanced p c.base 190 m190 (c.frame+200) (c.a.q.finish.kill.free.outbound)
  obtain ⟨h190,l191⟩ := l190.store (j:=191) (ptr:=c.frame) (a:=c.frame+200) (word:=c.a.q.finish.kill.free.outbound) e
    (.Regidx 17) (.Regidx 2) 200 rfl ok190 (e.writeAligned _ ok190) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p190_2)) (reg17 _ _ ((prepare_read (by decide)).trans p190_17)) rfl
  have r190 : Recorded c (event c.base 190 (some (c.frame+200,8))) m190 m191 := by
    apply h190.recorded
    change event c.base 190 ((m190.regs.get? .x2).map fun a => (a+200#64,8)) = _
    rw [p190_2]; rfl
  have p191_16 : m191.regs.get? .x16 = some (c.a.gossip) := by
    simp (disch := decide) only [m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok191 : c.access (c.a.gossip+88) 8 := ⟨rfl,(.inr (.stateWord fit88))⟩
  have value191 : loadWord p m191 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound := by
    rw [readView]
    simp only [m191,m190,m189,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.gossip+88) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit88) hy)))]
    exact val187
  let m192 := advanceRegister c.base 191 m191 .x17 (c.a.q.finish.kill.free.inbound)
  obtain ⟨h191,l192⟩ := l191.load (j:=192) (ptr:=c.a.gossip) (a:=c.a.gossip+88) (word:=c.a.q.finish.kill.free.inbound) e
    (.Regidx 16) (.Regidx 17) 88 .x17 id rfl ok191 (e.readAligned _ _ ok191) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p191_16)) value191 put17 rfl (by decide) rfl
  have r191 : Recorded c (event c.base 191 (some (c.a.gossip+88,8))) m191 m192 := by
    apply h191.recorded
    change event c.base 191 ((m191.regs.get? .x16).map fun a => (a+88#64,8)) = _
    rw [p191_16]; rfl
  have p192_2 : m192.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m192,m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p192_17 : m192.regs.get? .x17 = some (c.a.q.finish.kill.free.inbound) := by
    simp (disch := decide) only [m192,m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok192 : c.writable (c.frame+208) := (.inl ⟨208,by decide,by decide,by decide,rfl⟩)
  let m193 := storeAdvanced p c.base 192 m192 (c.frame+208) (c.a.q.finish.kill.free.inbound)
  obtain ⟨h192,l193⟩ := l192.store (j:=193) (ptr:=c.frame) (a:=c.frame+208) (word:=c.a.q.finish.kill.free.inbound) e
    (.Regidx 17) (.Regidx 2) 208 rfl ok192 (e.writeAligned _ ok192) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p192_2)) (reg17 _ _ ((prepare_read (by decide)).trans p192_17)) rfl
  have r192 : Recorded c (event c.base 192 (some (c.frame+208,8))) m192 m193 := by
    apply h192.recorded
    change event c.base 192 ((m192.regs.get? .x2).map fun a => (a+208#64,8)) = _
    rw [p192_2]; rfl
  have p193_16 : m193.regs.get? .x16 = some (c.a.gossip) := by
    simp (disch := decide) only [m193,m192,m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok193 : c.access (c.a.gossip+72) 8 := ⟨rfl,(.inr (.stateWord fit72))⟩
  have value193 : loadWord p m193 (c.a.gossip+72) = c.a.q.finish.kill.free.flags := by
    rw [readView]
    simp only [m193,m192,m191,m190,m189,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+208) (fun y hx hy => e.stackApart y (e.slot _ ⟨208,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy))), Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy)))]
    exact val189
  let m194 := advanceRegister c.base 193 m193 .x17 (c.a.q.finish.kill.free.flags)
  obtain ⟨h193,l194⟩ := l193.load (j:=194) (ptr:=c.a.gossip) (a:=c.a.gossip+72) (word:=c.a.q.finish.kill.free.flags) e
    (.Regidx 16) (.Regidx 17) 72 .x17 id rfl ok193 (e.readAligned _ _ ok193) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p193_16)) value193 put17 rfl (by decide) rfl
  have r193 : Recorded c (event c.base 193 (some (c.a.gossip+72,8))) m193 m194 := by
    apply h193.recorded
    change event c.base 193 ((m193.regs.get? .x16).map fun a => (a+72#64,8)) = _
    rw [p193_16]; rfl
  have p194_2 : m194.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p194_17 : m194.regs.get? .x17 = some (c.a.q.finish.kill.free.flags) := by
    simp (disch := decide) only [m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok194 : c.writable (c.frame+216) := (.inl ⟨216,by decide,by decide,by decide,rfl⟩)
  let m195 := storeAdvanced p c.base 194 m194 (c.frame+216) (c.a.q.finish.kill.free.flags)
  obtain ⟨h194,l195⟩ := l194.store (j:=195) (ptr:=c.frame) (a:=c.frame+216) (word:=c.a.q.finish.kill.free.flags) e
    (.Regidx 17) (.Regidx 2) 216 rfl ok194 (e.writeAligned _ ok194) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p194_2)) (reg17 _ _ ((prepare_read (by decide)).trans p194_17)) rfl
  have r194 : Recorded c (event c.base 194 (some (c.frame+216,8))) m194 m195 := by
    apply h194.recorded
    change event c.base 194 ((m194.regs.get? .x2).map fun a => (a+216#64,8)) = _
    rw [p194_2]; rfl
  have fr190 : Same c p s m190 := Same.advance h.frame c.base 189 .x17 (c.a.q.finish.kill.free.outbound)
  have fr191 : Same c p s m191 := store_frame e fr190 ok190
  have fr192 : Same c p s m192 := Same.advance fr191 c.base 191 .x17 (c.a.q.finish.kill.free.inbound)
  have fr193 : Same c p s m193 := store_frame e fr192 ok192
  have fr194 : Same c p s m194 := Same.advance fr193 c.base 193 .x17 (c.a.q.finish.kill.free.flags)
  have fr195 : Same c p s m195 := store_frame e fr194 ok194
  have mem : view p m195 = ((((view p t).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) := by
    simp only [m195,m194,m193,m192,m191,m190,m189,kept_view,store_view e]
  have saved : Slots c s (view p m195) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.outbound)) 208 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.inbound)) 216 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.flags))
  refine ⟨m195,(r189 (r190 (r191 (r192 (r193 (r194 (.done _))))))),⟨⟨l195.stable,fr195,saved⟩,l195.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]


end Libp2p.YamuxFrame.RISCV64
