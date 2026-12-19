import Proofs.GossipPeerDownRISCV64Row
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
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

variable {cell topic count : Word} {row : Row}

theorem remaining (e : Boundary c p s) (slots : Slots c p t cell topic count) :
    loadWord p (storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) = count := by
  rw [loadStore (t:=storeWord p (t) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [loadStore (t:=t) (x:=c.frame+32) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  exact slots.left

theorem advancedSlots (e : Boundary c p s) (slots : Slots c p t cell topic count) :
    Slots c p (storeWord p (storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) (count-1)) (cell+64) (topic+456) (count-1) := by
  constructor
  · rw [loadStore (t:=storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+56) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=storeWord p (t) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame+32) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (t:=storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+8) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=storeWord p (t) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame+32) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.time
  · rw [loadStore (t:=storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+16) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=storeWord p (t) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame+32) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.cfg
  · rw [loadStore (t:=storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+24) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inl rfl))))),writeView,if_pos rfl]
  · rw [loadStore (t:=storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+32) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=storeWord p (t) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame+32) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inl rfl))))) (canRead (.inl (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]
  · rw [loadStore (t:=storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (x:=c.frame+24) (y:=c.frame+40) e (.inl (.inr (.inr (.inl rfl)))) (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=storeWord p (t) (c.frame+32) (cell+64)) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_pos rfl]

theorem advancing (e : Boundary c p s) :
    Delta p c.stackBytes t (storeWord p (storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) (count-1)) := by
  have d0 := Delta.refl p c.stackBytes t
  have d1 := Delta.word e d0 (a:=c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl)))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inl rfl)))) i hi)) (cell+64)
  have d2 := Delta.word e d1 (a:=c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inr (.inr (.inl rfl))))) i hi)) (topic+456)
  have d3 := Delta.word e d2 (a:=c.frame+24) (.inl (.inr (.inr (.inl rfl))))
    (fun i hi => Or.inl (e.inFrame _ (.inr (.inr (.inl rfl))) i hi)) (count-1)
  exact d3

theorem advanced (e : Boundary c p s)
    (l47 : Live c p s t 47) (sp : t.regs.get? .x2 = some c.frame)
    (cellAt : t.regs.get? .x10 = some cell) (topicAt : t.regs.get? .x11 = some topic)
    (slots : Slots c p t cell topic count) :
    ∃ u, Segment c.base c.caller t (advance c) u ∧ Live c p s u 15 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = (storeWord p (storeWord p (storeWord p (t) (c.frame+32) (cell+64)) (c.frame+40) (topic+456)) (c.frame+24) (count-1)).mem ∧ controls u = controls t := by
  let m47 := t
  have p47_10 : m47.regs.get? .x10 = some (cell) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex47 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 47 m47) _ (.Regidx 10) (.Regidx 10) .ADDI (cell) 64
    (reg10 _ _ ((prepare_read (by decide)).trans p47_10)) (put10 _ _)
  let m48 := advanceRegister c.base 47 m47 .x10 (cell+64)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x10 (cell+64) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have p48_11 : m48.regs.get? .x11 = some (topic) := by
    simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex48 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 48 m48) _ (.Regidx 11) (.Regidx 11) .ADDI (topic) 456
    (reg11 _ _ ((prepare_read (by decide)).trans p48_11)) (put11 _ _)
  let m49 := advanceRegister c.base 48 m48 .x11 (topic+456)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x11 (topic+456) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have p49_2 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p49_10 : m49.regs.get? .x10 = some (cell+64) := by
    simp (disch := decide) only [m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok49 : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  let m50 := storeAdvanced p c.base 49 m49 (c.frame+32) (cell+64)
  obtain ⟨h49,l50⟩ := l49.store (j:=50) (ptr:=c.frame) (a:=c.frame+32) (word:=cell+64) e
    (.Regidx 10) (.Regidx 2) 32 rfl ok49 (alignWrite e ok49) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p49_2)) (reg10 _ _ ((prepare_read (by decide)).trans p49_10)) rfl
  have r49 : Recorded c (event c.base 49 (some (c.frame+32,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p49_2]; rfl
  have p50_2 : m50.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p50_11 : m50.regs.get? .x11 = some (topic+456) := by
    simp (disch := decide) only [m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok50 : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  let m51 := storeAdvanced p c.base 50 m50 (c.frame+40) (topic+456)
  obtain ⟨h50,l51⟩ := l50.store (j:=51) (ptr:=c.frame) (a:=c.frame+40) (word:=topic+456) e
    (.Regidx 11) (.Regidx 2) 40 rfl ok50 (alignWrite e ok50) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p50_2)) (reg11 _ _ ((prepare_read (by decide)).trans p50_11)) rfl
  have r50 : Recorded c (event c.base 50 (some (c.frame+40,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p50_2]; rfl
  have p51_2 : m51.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok51 : c.readable (c.frame+24) 8 := (canRead (.inl (.inr (.inr (.inl rfl)))))
  have value51 : loadWord p m51 (c.frame+24) = count := by
    exact remaining (t:=t) e slots
  let m52 := advanceRegister c.base 51 m51 .x5 (count)
  obtain ⟨h51,l52⟩ := l51.load (j:=52) (ptr:=c.frame) (a:=c.frame+24) (word:=count) e
    (.Regidx 2) (.Regidx 5) 24 .x5 id rfl ok51 (e.aligned _ ok51) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p51_2)) value51 put5 rfl (by decide) rfl
  have r51 : Recorded c (event c.base 51 (some (c.frame+24,8))) m51 m52 := by
    apply h51.recorded
    change event c.base 51 ((m51.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p51_2]; rfl
  have p52_5 : m52.regs.get? .x5 = some (count) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ex52 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 52 m52) _ (.Regidx 5) (.Regidx 5) .ADDI (count) 4095
    (reg5 _ _ ((prepare_read (by decide)).trans p52_5)) (put5 _ _)
  have decr : BehaviourPenalty.RISCV64.immediateResult .ADDI count 4095 = count-1 := by
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [decr] at ex52
  let m53 := advanceRegister c.base 52 m52 .x5 (count-1)
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x5 (count-1) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have p53_2 : m53.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have p53_5 : m53.regs.get? .x5 = some (count-1) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]
  have ok53 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inl rfl))))
  let m54 := storeAdvanced p c.base 53 m53 (c.frame+24) (count-1)
  obtain ⟨h53,l54⟩ := l53.store (j:=54) (ptr:=c.frame) (a:=c.frame+24) (word:=count-1) e
    (.Regidx 5) (.Regidx 2) 24 rfl ok53 (alignWrite e ok53) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p53_2)) (reg5 _ _ ((prepare_read (by decide)).trans p53_5)) rfl
  have r53 : Recorded c (event c.base 53 (some (c.frame+24,8))) m53 m54 := by
    apply h53.recorded
    change event c.base 53 ((m53.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p53_2]; rfl
  let m55 := redirect c.base 54 15 m54
  obtain ⟨edge,done⟩ := stepJump (j:=15) e l54 (-156) rfl rfl
  have r54 : Recorded c (event c.base 54) m54 m55 := edge.recorded rfl
  refine ⟨m55,(r47 (r48 (r49 (r50 (r51 (r52 (r53 (r54 (.done _))))))))),done,?_,rfl,?_⟩
  all_goals simp (disch := decide) only [controls,m55,m54,m53,m52,m51,m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,sp,cellAt,topicAt]

end Libp2p.GossipPeerDown.RISCV64
