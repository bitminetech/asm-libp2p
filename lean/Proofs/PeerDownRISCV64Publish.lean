import Proofs.PeerDownRISCV64Source
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem publish (e : Boundary c p s) (l17 : Live c p s t 17)
    (sp : t.regs.get? .x2 = some c.frame)
    (slots : Slots c p t) (old : Original c.a (loadWord p t))
    (room : ShellEvent.Fits c.a.q.action) (count : loadWord p t (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action)) :
    ∃ u, Segment c.base c.caller t (publishEvents c) u ∧ Live c p s u 30 ∧
      u.mem = (storeWord p (storeWord p t (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)).mem ∧ controls u = controls t ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x11 = some c.a.peer ∧
      u.regs.get? .x7 = some (word c.a.q.id.length) ∧ u.regs.get? .x12 = some c.a.record := by
  have size : loadWord p (storeWord p t (c.a.record+16) (handle c.a.q)) (c.a.peer+16) = word c.a.q.id.length := by
    have sep : c.a.peer+16 ≠ c.a.record+16 := by
      intro eq
      have full : covers c.a.peer 184 (c.a.peer+16) := ⟨16,by decide,rfl⟩
      apply e.geometry.separate _ (e.geometry.peerLayout _ full).1
      rw [eq]
      exact e.geometry.actionFields _ ⟨room,.inl rfl⟩ _ ⟨0,by decide,by simp [GossipPeerDown.word]⟩
    rw [loadStore (t:=t) (x:=c.a.record+16) (y:=c.a.peer+16) e
        (.inr (.inr ⟨room,.inl rfl⟩)) ⟨rfl,.inr (.inl (.inr (.inl rfl)))⟩,writeView,if_neg sep]
    exact old.length
  let m17 := t
  have p17_2 : m17.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok17 : c.readable (c.frame+64) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have value17 : loadWord p m17 (c.frame+64) = c.a.actions := by
    exact slots.actions
  let m18 := advanceRegister c.base 17 m17 .x12 (c.a.actions)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.frame) (a:=c.frame+64) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 64 .x12 id rfl ok17 (e.aligned _ ok17) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p17_2)) value17 put12 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+64,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p17_2]; rfl
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok18 : c.readable (c.frame+72) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have value18 : loadWord p m18 (c.frame+72) = c.a.peer := by
    exact slots.peer
  let m19 := advanceRegister c.base 18 m18 .x11 (c.a.peer)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+72) (word:=c.a.peer) e
    (.Regidx 2) (.Regidx 11) 72 .x11 id rfl ok18 (e.aligned _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) value18 put11 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+72,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p18_2]; rfl
  have p19_12 : m19.regs.get? .x12 = some (c.a.actions) := by
    simp (disch := decide) only [m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok19 : c.readable (c.a.actions+16) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (.inr (.inr (.inl (.inr (.inr rfl)))))))))⟩
  have value19 : loadWord p m19 (c.a.actions+16) = word (ShellEvent.newCount c.a.q.action) := by
    exact count
  let m20 := advanceRegister c.base 19 m19 .x5 (word (ShellEvent.newCount c.a.q.action))
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.a.actions) (a:=c.a.actions+16) (word:=word (ShellEvent.newCount c.a.q.action)) e
    (.Regidx 12) (.Regidx 5) 16 .x5 id rfl ok19 (e.aligned _ ok19) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p19_12)) value19 put5 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.a.actions+16,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x12).map fun a => (a+16#64,8)) = _
    rw [p19_12]; rfl
  have p20_12 : m20.regs.get? .x12 = some (c.a.actions) := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p20_5 : m20.regs.get? .x5 = some (word (ShellEvent.newCount c.a.q.action)) := by
    simp (disch := decide) only [m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ex20 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 20 m20) _ (.Regidx 12) (.Regidx 5) (.Regidx 12) .ADD (c.a.actions) (word (ShellEvent.newCount c.a.q.action))
    (reg12 _ _ ((prepare_read (by decide)).trans p20_12)) (reg5 _ _ ((prepare_read (by decide)).trans p20_5)) (put12 _ _)
  let m21 := advanceRegister c.base 20 m20 .x12 (c.a.actions + word (ShellEvent.newCount c.a.q.action))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x12 (c.a.actions + word (ShellEvent.newCount c.a.q.action)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_12 : m21.regs.get? .x12 = some (c.a.actions + word (ShellEvent.newCount c.a.q.action)) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ex21 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 21 m21) _ (.Regidx 12) (.Regidx 12) .ADDI (c.a.actions + word (ShellEvent.newCount c.a.q.action)) 4040
    (reg12 _ _ ((prepare_read (by decide)).trans p21_12)) (put12 _ _)
  have cursor : BehaviourPenalty.RISCV64.immediateResult .ADDI
      (c.a.actions + word (ShellEvent.newCount c.a.q.action)) 4040 = c.a.record := by
    rw [← recordCursor c.a room, BitVec.sub_eq_add_neg];rfl
  rw [cursor] at ex21
  let m22 := advanceRegister c.base 21 m21 .x12 (c.a.record)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x12 (c.a.record) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have p22_2 : m22.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok22 : c.readable (c.frame+56) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have value22 : loadWord p m22 (c.frame+56) = c.a.request := by
    exact slots.request
  let m23 := advanceRegister c.base 22 m22 .x5 (c.a.request)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.request) e
    (.Regidx 2) (.Regidx 5) 56 .x5 id rfl ok22 (e.aligned _ ok22) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p22_2)) value22 put5 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.frame+56,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p22_2]; rfl
  have p23_5 : m23.regs.get? .x5 = some (c.a.request) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok23 : c.readable (c.a.request) 8 := ⟨rfl,(.inr (.inr (.inl (.inl rfl))))⟩
  have value23 : loadWord p m23 (c.a.request) = c.a.q.departure.peer := by
    exact old.index
  let m24 := advanceRegister c.base 23 m23 .x5 (c.a.q.departure.peer)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.a.request) (a:=c.a.request) (word:=c.a.q.departure.peer) e
    (.Regidx 5) (.Regidx 5) 0 .x5 id rfl ok23 (e.aligned _ ok23) (by change c.a.request + 0#64 = _; simp)
    (reg5 _ _ ((prepare_read (by decide)).trans p23_5)) value23 put5 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.a.request,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x5).map fun a => (a+0#64,8)) = _
    rw [p23_5]; simp
  have p24_11 : m24.regs.get? .x11 = some (c.a.peer) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok24 : c.readable (c.a.peer) 8 := ⟨rfl,(.inr (.inl (.inl (.inl (.inl rfl)))))⟩
  have value24 : loadWord p m24 (c.a.peer) = (1#32 ++ c.a.q.generation) := by
    exact old.generation
  let m25 := advanceRegister c.base 24 m24 .x6 ((1#32 ++ c.a.q.generation))
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.a.peer) (a:=c.a.peer) (word:=(1#32 ++ c.a.q.generation)) e
    (.Regidx 11) (.Regidx 6) 0 .x6 id rfl ok24 (e.aligned _ ok24) (by change c.a.peer + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p24_11)) value24 put6 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.a.peer,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p24_11]; simp
  have p25_6 : m25.regs.get? .x6 = some ((1#32 ++ c.a.q.generation)) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ex25 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 25 m25) _ (.Regidx 6) (.Regidx 6) .SLLI ((1#32 ++ c.a.q.generation)) 32
    (reg6 _ _ ((prepare_read (by decide)).trans p25_6)) (put6 _ _)
  let m26 := advanceRegister c.base 25 m25 .x6 (((1#32 ++ c.a.q.generation) <<< 32))
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x6 (((1#32 ++ c.a.q.generation) <<< 32)) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have p26_6 : m26.regs.get? .x6 = some (((1#32 ++ c.a.q.generation) <<< 32)) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p26_5 : m26.regs.get? .x5 = some (c.a.q.departure.peer) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ex26 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 26 m26) _ (.Regidx 6) (.Regidx 5) (.Regidx 6) .ADD (((1#32 ++ c.a.q.generation) <<< 32)) (c.a.q.departure.peer)
    (reg6 _ _ ((prepare_read (by decide)).trans p26_6)) (reg5 _ _ ((prepare_read (by decide)).trans p26_5)) (put6 _ _)
  have packed : BehaviourPenalty.RISCV64.registerResult .ADD
      ((1#32 ++ c.a.q.generation) <<< 32) c.a.q.departure.peer = handle c.a.q := oldHandle e.geometry
  rw [packed] at ex26
  let m27 := advanceRegister c.base 26 m26 .x6 (handle c.a.q)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x6 (handle c.a.q) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have p27_12 : m27.regs.get? .x12 = some (c.a.record) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p27_6 : m27.regs.get? .x6 = some (handle c.a.q) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok27 : c.writable (c.a.record+16) := (.inr (.inr ⟨room,.inl rfl⟩))
  let m28 := storeAdvanced p c.base 27 m27 (c.a.record+16) (handle c.a.q)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (ptr:=c.a.record) (a:=c.a.record+16) (word:=handle c.a.q) e
    (.Regidx 6) (.Regidx 12) 16 rfl ok27 (alignWrite e ok27) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p27_12)) (reg6 _ _ ((prepare_read (by decide)).trans p27_6)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.a.record+16,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x12).map fun a => (a+16#64,8)) = _
    rw [p27_12]; rfl
  have p28_11 : m28.regs.get? .x11 = some (c.a.peer) := by
    simp (disch := decide) only [m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok28 : c.readable (c.a.peer+16) 8 := ⟨rfl,(.inr (.inl (.inr (.inl rfl))))⟩
  have value28 : loadWord p m28 (c.a.peer+16) = word c.a.q.id.length := by
    exact size
  let m29 := advanceRegister c.base 28 m28 .x7 (word c.a.q.id.length)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.a.peer) (a:=c.a.peer+16) (word:=word c.a.q.id.length) e
    (.Regidx 11) (.Regidx 7) 16 .x7 id rfl ok28 (e.aligned _ ok28) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p28_11)) value28 put7 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.a.peer+16,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p28_11]; rfl
  have p29_12 : m29.regs.get? .x12 = some (c.a.record) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p29_7 : m29.regs.get? .x7 = some (word c.a.q.id.length) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok29 : c.writable (c.a.record+24) := (.inr (.inr ⟨room,.inr rfl⟩))
  let m30 := storeAdvanced p c.base 29 m29 (c.a.record+24) (word c.a.q.id.length)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (ptr:=c.a.record) (a:=c.a.record+24) (word:=word c.a.q.id.length) e
    (.Regidx 7) (.Regidx 12) 24 rfl ok29 (alignWrite e ok29) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans p29_12)) (reg7 _ _ ((prepare_read (by decide)).trans p29_7)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.a.record+24,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x12).map fun a => (a+24#64,8)) = _
    rw [p29_12]; rfl
  refine ⟨m30,(r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (r26 (r27 (r28 (r29 (.done _)))))))))))))),l30,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m30,m29,m28,m27,m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,sp]

end Libp2p.PeerDown.RISCV64
