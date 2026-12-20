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

theorem getKind (e : Boundary c p s)
    (h : At c p s t (c.base+616))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit32 : ∀ y, covers (c.a.row+32) 8 y → covers c.a.state c.a.extent y)
    (val154 : (view p t).read64 (c.a.row+32) = c.a.q.finish.kill.free.kind) :
    ∃ u, Segment c.base c.caller t (getKindEvents c) u ∧ At c p s u (c.base+632) ∧
      (view p u) = ((view p t).write64 (c.frame+120) ((0#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x16 = some ((c.a.q.finish.kill.free.kind - 1)) := by
  let m154 := t
  have l154 : Live c p s m154 154 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex154 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 154 m154) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same154 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same154] at ex154
  let m155 := advanceRegister c.base 154 m154 .x16 ((0#64))
  obtain ⟨h154,l155⟩ := l154.writeReg (j:=155) e .x16 ((0#64)) rfl (by decide) rfl ex154
  have r154 : Recorded c (event c.base 154) m154 m155 := h154.recorded rfl
  have p155_2 : m155.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p155_16 : m155.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok155 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m156 := storeAdvanced p c.base 155 m155 (c.frame+120) ((0#64))
  obtain ⟨h155,l156⟩ := l155.store (j:=156) (ptr:=c.frame) (a:=c.frame+120) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok155 (e.writeAligned _ ok155) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p155_2)) (reg16 _ _ ((prepare_read (by decide)).trans p155_16)) rfl
  have r155 : Recorded c (event c.base 155 (some (c.frame+120,8))) m155 m156 := by
    apply h155.recorded
    change event c.base 155 ((m155.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p155_2]; rfl
  have p156_13 : m156.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m156,m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok156 : c.access (c.a.row+32) 8 := ⟨rfl,(.inr (.stateWord fit32))⟩
  have value156 : loadWord p m156 (c.a.row+32) = c.a.q.finish.kill.free.kind := by
    rw [readView]
    simp only [m156,m155,m154,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+32) (keepStore _ _ (p:=c.frame+120) (fun y hx hy => e.stackApart y (e.slot _ ⟨120,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit32) hy)))]
    exact val154
  let m157 := advanceRegister c.base 156 m156 .x16 (c.a.q.finish.kill.free.kind)
  obtain ⟨h156,l157⟩ := l156.load (j:=157) (ptr:=c.a.row) (a:=c.a.row+32) (word:=c.a.q.finish.kill.free.kind) e
    (.Regidx 13) (.Regidx 16) 32 .x16 id rfl ok156 (e.readAligned _ _ ok156) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p156_13)) value156 put16 rfl (by decide) rfl
  have r156 : Recorded c (event c.base 156 (some (c.a.row+32,8))) m156 m157 := by
    apply h156.recorded
    change event c.base 156 ((m156.regs.get? .x13).map fun a => (a+32#64,8)) = _
    rw [p156_13]; rfl
  have p157_16 : m157.regs.get? .x16 = some (c.a.q.finish.kill.free.kind) := by
    simp (disch := decide) only [m157,m156,m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ex157 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 157 m157) _ (.Regidx 16) (.Regidx 16) .ADDI (c.a.q.finish.kill.free.kind) 4095
    (reg16 _ _ ((prepare_read (by decide)).trans p157_16)) (put16 _ _)
  have subOne (a : Word) : BehaviourPenalty.RISCV64.immediateResult .ADDI a 4095 = a - 1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [subOne] at ex157
  let m158 := advanceRegister c.base 157 m157 .x16 ((c.a.q.finish.kill.free.kind - 1))
  obtain ⟨h157,l158⟩ := l157.writeReg (j:=158) e .x16 ((c.a.q.finish.kill.free.kind - 1)) rfl (by decide) rfl ex157
  have r157 : Recorded c (event c.base 157) m157 m158 := h157.recorded rfl
  have fr155 : Same c p s m155 := Same.advance h.frame c.base 154 .x16 ((0#64))
  have fr156 : Same c p s m156 := store_frame e fr155 ok155
  have fr157 : Same c p s m157 := Same.advance fr156 c.base 156 .x16 (c.a.q.finish.kill.free.kind)
  have fr158 : Same c p s m158 := Same.advance fr157 c.base 157 .x16 ((c.a.q.finish.kill.free.kind - 1))
  have mem : view p m158 = ((view p t).write64 (c.frame+120) ((0#64))) := by
    simp only [m158,m157,m156,m155,m154,kept_view,store_view e]
  have saved : Slots c s (view p m158) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m158,(r154 (r155 (r156 (r157 (.done _))))),⟨⟨l158.stable,fr158,saved⟩,l158.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m158,m157,m156,m155,m154,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem getPeer (e : Boundary c p s)
    (h : At c p s t (c.base+640))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (fit56 : ∀ y, covers (c.a.row+56) 8 y → covers c.a.state c.a.extent y)
    (val157 : (view p t).read64 (c.a.row+56) = c.a.q.finish.kill.free.peer) :
    ∃ u, Segment c.base c.caller t (getPeerEvents c) u ∧ At c p s u (c.base+644) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (c.a.q.finish.kill.free.peer) := by
  let m160 := t
  have l160 : Live c p s m160 160 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p160_13 : m160.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m160,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok160 : c.access (c.a.row+56) 8 := ⟨rfl,(.inr (.stateWord fit56))⟩
  have value160 : loadWord p m160 (c.a.row+56) = c.a.q.finish.kill.free.peer := by
    rw [readView]
    simp only [m160,kept_view,store_view e]
    exact val157
  let m161 := advanceRegister c.base 160 m160 .x16 (c.a.q.finish.kill.free.peer)
  obtain ⟨h160,l161⟩ := l160.load (j:=161) (ptr:=c.a.row) (a:=c.a.row+56) (word:=c.a.q.finish.kill.free.peer) e
    (.Regidx 13) (.Regidx 16) 56 .x16 id rfl ok160 (e.readAligned _ _ ok160) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p160_13)) value160 put16 rfl (by decide) rfl
  have r160 : Recorded c (event c.base 160 (some (c.a.row+56,8))) m160 m161 := by
    apply h160.recorded
    change event c.base 160 ((m160.regs.get? .x13).map fun a => (a+56#64,8)) = _
    rw [p160_13]; rfl
  have fr161 : Same c p s m161 := Same.advance h.frame c.base 160 .x16 (c.a.q.finish.kill.free.peer)
  have mem : view p m161 = (view p t) := by
    simp only [m161,m160,kept_view,store_view e]
  have saved : Slots c s (view p m161) := by
    simp only [mem]
    exact h.saved
  refine ⟨m161,(r160 (.done _)),⟨⟨l161.stable,fr161,saved⟩,l161.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m161,m160,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]


theorem locatePeer (e : Boundary c p s)
    (h : At c p s t (c.base+652))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (c.a.q.finish.kill.free.peer))
    (fit1328 : ∀ y, covers (c.a.state+1328) 8 y → covers c.a.state c.a.extent y)
    (val161 : (view p t).read64 (c.a.state+1328) = word c.a.q.finish.kill.free.peers) :
    ∃ u, Segment c.base c.caller t (locatePeerEvents c) u ∧ At c p s u (c.base+676) ∧
      (view p u) = ((view p t).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (c.a.gossip) := by
  have addr : (c.a.q.finish.kill.free.peer * 184#64 + word c.a.q.finish.kill.free.peers) + c.a.state = c.a.gossip := BitVec.add_comm _ _
  let m163 := t
  have l163 : Live c p s m163 163 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex163 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 163 m163) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 184
    rfl (put17 _ _)
  let m164 := advanceRegister c.base 163 m163 .x17 ((184#64))
  obtain ⟨h163,l164⟩ := l163.writeReg (j:=164) e .x17 ((184#64)) rfl (by decide) rfl ex163
  have r163 : Recorded c (event c.base 163) m163 m164 := h163.recorded rfl
  have p164_16 : m164.regs.get? .x16 = some (c.a.q.finish.kill.free.peer) := by
    simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p164_17 : m164.regs.get? .x17 = some ((184#64)) := by
    simp (disch := decide) only [m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex164 := ShellSize.RISCV64.execute_multiply (prepared c.base 164 m164) (.Regidx 16) (.Regidx 17) (.Regidx 16) _ _ _
    (reg16 _ _ ((prepare_read (by decide)).trans p164_16)) (reg17 _ _ ((prepare_read (by decide)).trans p164_17)) (put16 _ _)
  let m165 := advanceRegister c.base 164 m164 .x16 ((c.a.q.finish.kill.free.peer * (184#64)))
  obtain ⟨h164,l165⟩ := l164.writeReg (j:=165) e .x16 ((c.a.q.finish.kill.free.peer * (184#64))) rfl (by decide) rfl ex164
  have r164 : Recorded c (event c.base 164) m164 m165 := h164.recorded rfl
  have p165_10 : m165.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok165 : c.access (c.a.state+1328) 8 := ⟨rfl,(.inr (.stateWord fit1328))⟩
  have value165 : loadWord p m165 (c.a.state+1328) = word c.a.q.finish.kill.free.peers := by
    rw [readView]
    simp only [m165,m164,m163,kept_view,store_view e]
    exact val161
  let m166 := advanceRegister c.base 165 m165 .x17 (word c.a.q.finish.kill.free.peers)
  obtain ⟨h165,l166⟩ := l165.load (j:=166) (ptr:=c.a.state) (a:=c.a.state+1328) (word:=word c.a.q.finish.kill.free.peers) e
    (.Regidx 10) (.Regidx 17) 1328 .x17 id rfl ok165 (e.readAligned _ _ ok165) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p165_10)) value165 put17 rfl (by decide) rfl
  have r165 : Recorded c (event c.base 165 (some (c.a.state+1328,8))) m165 m166 := by
    apply h165.recorded
    change event c.base 165 ((m165.regs.get? .x10).map fun a => (a+1328#64,8)) = _
    rw [p165_10]; rfl
  have p166_16 : m166.regs.get? .x16 = some ((c.a.q.finish.kill.free.peer * (184#64))) := by
    simp (disch := decide) only [m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p166_17 : m166.regs.get? .x17 = some (word c.a.q.finish.kill.free.peers) := by
    simp (disch := decide) only [m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex166 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 166 m166) _ (.Regidx 16) (.Regidx 17) (.Regidx 16) .ADD ((c.a.q.finish.kill.free.peer * (184#64))) (word c.a.q.finish.kill.free.peers)
    (reg16 _ _ ((prepare_read (by decide)).trans p166_16)) (reg17 _ _ ((prepare_read (by decide)).trans p166_17)) (put16 _ _)
  let m167 := advanceRegister c.base 166 m166 .x16 (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  obtain ⟨h166,l167⟩ := l166.writeReg (j:=167) e .x16 (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) rfl (by decide) rfl ex166
  have r166 : Recorded c (event c.base 166) m166 m167 := h166.recorded rfl
  have p167_2 : m167.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m167,m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p167_16 : m167.regs.get? .x16 = some (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) := by
    simp (disch := decide) only [m167,m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok167 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m168 := storeAdvanced p c.base 167 m167 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  obtain ⟨h167,l168⟩ := l167.store (j:=168) (ptr:=c.frame) (a:=c.frame+120) (word:=((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok167 (e.writeAligned _ ok167) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p167_2)) (reg16 _ _ ((prepare_read (by decide)).trans p167_16)) rfl
  have r167 : Recorded c (event c.base 167 (some (c.frame+120,8))) m167 m168 := by
    apply h167.recorded
    change event c.base 167 ((m167.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p167_2]; rfl
  have p168_16 : m168.regs.get? .x16 = some (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) := by
    simp (disch := decide) only [m168,m167,m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p168_10 : m168.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m168,m167,m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex168 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 168 m168) _ (.Regidx 16) (.Regidx 10) (.Regidx 16) .ADD (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)) (c.a.state)
    (reg16 _ _ ((prepare_read (by decide)).trans p168_16)) (reg10 _ _ ((prepare_read (by decide)).trans p168_10)) (put16 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex168
  let m169 := advanceRegister c.base 168 m168 .x16 (c.a.gossip)
  obtain ⟨h168,l169⟩ := l168.writeReg (j:=169) e .x16 (c.a.gossip) rfl (by decide) rfl ex168
  have r168 : Recorded c (event c.base 168) m168 m169 := h168.recorded rfl
  have fr164 : Same c p s m164 := Same.advance h.frame c.base 163 .x17 ((184#64))
  have fr165 : Same c p s m165 := Same.advance fr164 c.base 164 .x16 ((c.a.q.finish.kill.free.peer * (184#64)))
  have fr166 : Same c p s m166 := Same.advance fr165 c.base 165 .x17 (word c.a.q.finish.kill.free.peers)
  have fr167 : Same c p s m167 := Same.advance fr166 c.base 166 .x16 (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  have fr168 : Same c p s m168 := store_frame e fr167 ok167
  have fr169 : Same c p s m169 := Same.advance fr168 c.base 168 .x16 (c.a.gossip)
  have mem : view p m169 = ((view p t).write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) := by
    simp only [m169,m168,m167,m166,m165,m164,m163,kept_view,store_view e]
  have saved : Slots c s (view p m169) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)))
  refine ⟨m169,(r163 (r164 (r165 (r166 (r167 (r168 (.done _))))))),⟨⟨l169.stable,fr169,saved⟩,l169.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m169,m168,m167,m166,m165,m164,m163,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]


theorem copyPeer (e : Boundary c p s)
    (h : At c p s t (c.base+676))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (c.a.gossip))
    (fit80 : ∀ y, covers (c.a.gossip+80) 8 y → covers c.a.state c.a.extent y)
    (val165 : (view p t).read64 (c.a.gossip+80) = c.a.q.finish.kill.free.outbound)
    (fit88 : ∀ y, covers (c.a.gossip+88) 8 y → covers c.a.state c.a.extent y)
    (val167 : (view p t).read64 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound)
    (fit72 : ∀ y, covers (c.a.gossip+72) 8 y → covers c.a.state c.a.extent y)
    (val169 : (view p t).read64 (c.a.gossip+72) = c.a.q.finish.kill.free.flags) :
    ∃ u, Segment c.base c.caller t (copyPeerEvents c) u ∧ At c p s u (c.base+700) ∧
      (view p u) = ((((view p t).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) ∧
      u.regs.get? .x10 = some (c.a.state) := by
  let m169 := t
  have l169 : Live c p s m169 169 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p169_16 : m169.regs.get? .x16 = some (c.a.gossip) := by
    simp (disch := decide) only [m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok169 : c.access (c.a.gossip+80) 8 := ⟨rfl,(.inr (.stateWord fit80))⟩
  have value169 : loadWord p m169 (c.a.gossip+80) = c.a.q.finish.kill.free.outbound := by
    rw [readView]
    simp only [m169,kept_view,store_view e]
    exact val165
  let m170 := advanceRegister c.base 169 m169 .x17 (c.a.q.finish.kill.free.outbound)
  obtain ⟨h169,l170⟩ := l169.load (j:=170) (ptr:=c.a.gossip) (a:=c.a.gossip+80) (word:=c.a.q.finish.kill.free.outbound) e
    (.Regidx 16) (.Regidx 17) 80 .x17 id rfl ok169 (e.readAligned _ _ ok169) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p169_16)) value169 put17 rfl (by decide) rfl
  have r169 : Recorded c (event c.base 169 (some (c.a.gossip+80,8))) m169 m170 := by
    apply h169.recorded
    change event c.base 169 ((m169.regs.get? .x16).map fun a => (a+80#64,8)) = _
    rw [p169_16]; rfl
  have p170_2 : m170.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p170_17 : m170.regs.get? .x17 = some (c.a.q.finish.kill.free.outbound) := by
    simp (disch := decide) only [m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok170 : c.writable (c.frame+200) := (.inl ⟨200,by decide,by decide,by decide,rfl⟩)
  let m171 := storeAdvanced p c.base 170 m170 (c.frame+200) (c.a.q.finish.kill.free.outbound)
  obtain ⟨h170,l171⟩ := l170.store (j:=171) (ptr:=c.frame) (a:=c.frame+200) (word:=c.a.q.finish.kill.free.outbound) e
    (.Regidx 17) (.Regidx 2) 200 rfl ok170 (e.writeAligned _ ok170) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p170_2)) (reg17 _ _ ((prepare_read (by decide)).trans p170_17)) rfl
  have r170 : Recorded c (event c.base 170 (some (c.frame+200,8))) m170 m171 := by
    apply h170.recorded
    change event c.base 170 ((m170.regs.get? .x2).map fun a => (a+200#64,8)) = _
    rw [p170_2]; rfl
  have p171_16 : m171.regs.get? .x16 = some (c.a.gossip) := by
    simp (disch := decide) only [m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok171 : c.access (c.a.gossip+88) 8 := ⟨rfl,(.inr (.stateWord fit88))⟩
  have value171 : loadWord p m171 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound := by
    rw [readView]
    simp only [m171,m170,m169,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.gossip+88) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit88) hy)))]
    exact val167
  let m172 := advanceRegister c.base 171 m171 .x17 (c.a.q.finish.kill.free.inbound)
  obtain ⟨h171,l172⟩ := l171.load (j:=172) (ptr:=c.a.gossip) (a:=c.a.gossip+88) (word:=c.a.q.finish.kill.free.inbound) e
    (.Regidx 16) (.Regidx 17) 88 .x17 id rfl ok171 (e.readAligned _ _ ok171) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p171_16)) value171 put17 rfl (by decide) rfl
  have r171 : Recorded c (event c.base 171 (some (c.a.gossip+88,8))) m171 m172 := by
    apply h171.recorded
    change event c.base 171 ((m171.regs.get? .x16).map fun a => (a+88#64,8)) = _
    rw [p171_16]; rfl
  have p172_2 : m172.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p172_17 : m172.regs.get? .x17 = some (c.a.q.finish.kill.free.inbound) := by
    simp (disch := decide) only [m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok172 : c.writable (c.frame+208) := (.inl ⟨208,by decide,by decide,by decide,rfl⟩)
  let m173 := storeAdvanced p c.base 172 m172 (c.frame+208) (c.a.q.finish.kill.free.inbound)
  obtain ⟨h172,l173⟩ := l172.store (j:=173) (ptr:=c.frame) (a:=c.frame+208) (word:=c.a.q.finish.kill.free.inbound) e
    (.Regidx 17) (.Regidx 2) 208 rfl ok172 (e.writeAligned _ ok172) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p172_2)) (reg17 _ _ ((prepare_read (by decide)).trans p172_17)) rfl
  have r172 : Recorded c (event c.base 172 (some (c.frame+208,8))) m172 m173 := by
    apply h172.recorded
    change event c.base 172 ((m172.regs.get? .x2).map fun a => (a+208#64,8)) = _
    rw [p172_2]; rfl
  have p173_16 : m173.regs.get? .x16 = some (c.a.gossip) := by
    simp (disch := decide) only [m173,m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok173 : c.access (c.a.gossip+72) 8 := ⟨rfl,(.inr (.stateWord fit72))⟩
  have value173 : loadWord p m173 (c.a.gossip+72) = c.a.q.finish.kill.free.flags := by
    rw [readView]
    simp only [m173,m172,m171,m170,m169,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+208) (fun y hx hy => e.stackApart y (e.slot _ ⟨208,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy))), Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy)))]
    exact val169
  let m174 := advanceRegister c.base 173 m173 .x17 (c.a.q.finish.kill.free.flags)
  obtain ⟨h173,l174⟩ := l173.load (j:=174) (ptr:=c.a.gossip) (a:=c.a.gossip+72) (word:=c.a.q.finish.kill.free.flags) e
    (.Regidx 16) (.Regidx 17) 72 .x17 id rfl ok173 (e.readAligned _ _ ok173) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans p173_16)) value173 put17 rfl (by decide) rfl
  have r173 : Recorded c (event c.base 173 (some (c.a.gossip+72,8))) m173 m174 := by
    apply h173.recorded
    change event c.base 173 ((m173.regs.get? .x16).map fun a => (a+72#64,8)) = _
    rw [p173_16]; rfl
  have p174_2 : m174.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m174,m173,m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p174_17 : m174.regs.get? .x17 = some (c.a.q.finish.kill.free.flags) := by
    simp (disch := decide) only [m174,m173,m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok174 : c.writable (c.frame+216) := (.inl ⟨216,by decide,by decide,by decide,rfl⟩)
  let m175 := storeAdvanced p c.base 174 m174 (c.frame+216) (c.a.q.finish.kill.free.flags)
  obtain ⟨h174,l175⟩ := l174.store (j:=175) (ptr:=c.frame) (a:=c.frame+216) (word:=c.a.q.finish.kill.free.flags) e
    (.Regidx 17) (.Regidx 2) 216 rfl ok174 (e.writeAligned _ ok174) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p174_2)) (reg17 _ _ ((prepare_read (by decide)).trans p174_17)) rfl
  have r174 : Recorded c (event c.base 174 (some (c.frame+216,8))) m174 m175 := by
    apply h174.recorded
    change event c.base 174 ((m174.regs.get? .x2).map fun a => (a+216#64,8)) = _
    rw [p174_2]; rfl
  have fr170 : Same c p s m170 := Same.advance h.frame c.base 169 .x17 (c.a.q.finish.kill.free.outbound)
  have fr171 : Same c p s m171 := store_frame e fr170 ok170
  have fr172 : Same c p s m172 := Same.advance fr171 c.base 171 .x17 (c.a.q.finish.kill.free.inbound)
  have fr173 : Same c p s m173 := store_frame e fr172 ok172
  have fr174 : Same c p s m174 := Same.advance fr173 c.base 173 .x17 (c.a.q.finish.kill.free.flags)
  have fr175 : Same c p s m175 := store_frame e fr174 ok174
  have mem : view p m175 = ((((view p t).write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) := by
    simp only [m175,m174,m173,m172,m171,m170,m169,kept_view,store_view e]
  have saved : Slots c s (view p m175) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.outbound)) 208 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.inbound)) 216 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.flags))
  refine ⟨m175,(r169 (r170 (r171 (r172 (r173 (r174 (.done _))))))),⟨⟨l175.stable,fr175,saved⟩,l175.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m175,m174,m173,m172,m171,m170,m169,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]


end Libp2p.MplexFrame.RISCV64
