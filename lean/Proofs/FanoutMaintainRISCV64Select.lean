import Proofs.FanoutMaintainRISCV64Invoke
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure Selected (c : Call) (p : Mapping) (s t : Machine) : Prop extends At c p s t (c.base+336) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  topic : t.regs.get? .x14 = some c.a.topic
  limit : t.regs.get? .x15 = some (word (FanoutMaintain.limit c.a.q))
  drawn : Drawn c.a (view p t)

theorem carry (a b : Word) :
    BehaviourPenalty.RISCV64.branchTaken .BGEU a b = decide (b.toNat ≤ a.toNat) := by
  simp [BehaviourPenalty.RISCV64.branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt]

theorem selectLimit (e : Boundary c p s) (h : At c p s t (c.base+300))
    (data : Drawn c.a (view p t)) (len : (view p t).read64 (c.rangePtr+8) = word (pool c.a.q).length) :
    ∃ u, Segment c.base c.caller t (compareEvents c ++ (if (pool c.a.q).length < (deficit c.a.q) then lowerEvents c else [])) u ∧ Selected c p s u := by
  have fits : (word (pool c.a.q).length).toNat = (pool c.a.q).length := by
    have := pool_bound c.a.q
    have := e.geometry.count
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have boundDegree : deficit c.a.q < 2^64 := by
    have := e.geometry.degree
    unfold deficit goal
    split <;> omega
  have degreeFit : (word (deficit c.a.q)).toNat = (deficit c.a.q) := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt boundDegree]
  let m75 := t
  have l75 : Live c p s m75 75 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have size : (view p t).read64 (c.frame+72) = word (pool c.a.q).length := by
    simpa [Call.rangePtr,BitVec.add_assoc] using len
  have p75_2 : m75.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok75 : c.access (c.frame) 8 := (.inl ⟨rfl,.inl (.inl rfl)⟩)
  have value75 : loadWord p m75 (c.frame) = c.a.peers := by
    rw [readView]; exact h.saved.peers
  let m76 := advanceRegister c.base 75 m75 .x10 (c.a.peers)
  obtain ⟨h75,l76⟩ := l75.load (j:=76) (ptr:=c.frame) (a:=c.frame) (word:=c.a.peers) e
    (.Regidx 2) (.Regidx 10) 0 .x10 id rfl ok75 (e.readAligned _ _ ok75) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p75_2)) value75 put10 rfl (by decide) rfl
  have r75 : Recorded c (event c.base 75 (some (c.frame,8))) m75 m76 := by
    apply h75.recorded
    change event c.base 75 ((m75.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p75_2]; simp
  have p76_2 : m76.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok76 : c.access (c.frame+8) 8 := (.inl ⟨rfl,.inl (.inr (.inl rfl))⟩)
  have value76 : loadWord p m76 (c.frame+8) = c.a.column := by
    rw [readView]; exact h.saved.column
  let m77 := advanceRegister c.base 76 m76 .x11 (c.a.column)
  obtain ⟨h76,l77⟩ := l76.load (j:=77) (ptr:=c.frame) (a:=c.frame+8) (word:=c.a.column) e
    (.Regidx 2) (.Regidx 11) 8 .x11 id rfl ok76 (e.readAligned _ _ ok76) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p76_2)) value76 put11 rfl (by decide) rfl
  have r76 : Recorded c (event c.base 76 (some (c.frame+8,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p76_2]; rfl
  have p77_2 : m77.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok77 : c.access (c.frame+16) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
  have value77 : loadWord p m77 (c.frame+16) = c.a.transfer := by
    rw [readView]; exact h.saved.transfer
  let m78 := advanceRegister c.base 77 m77 .x12 (c.a.transfer)
  obtain ⟨h77,l78⟩ := l77.load (j:=78) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.transfer) e
    (.Regidx 2) (.Regidx 12) 16 .x12 id rfl ok77 (e.readAligned _ _ ok77) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p77_2)) value77 put12 rfl (by decide) rfl
  have r77 : Recorded c (event c.base 77 (some (c.frame+16,8))) m77 m78 := by
    apply h77.recorded
    change event c.base 77 ((m77.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p77_2]; rfl
  have p78_2 : m78.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m78,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok78 : c.access (c.frame+24) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩)
  have value78 : loadWord p m78 (c.frame+24) = c.a.list := by
    rw [readView]; exact h.saved.list
  let m79 := advanceRegister c.base 78 m78 .x13 (c.a.list)
  obtain ⟨h78,l79⟩ := l78.load (j:=79) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.list) e
    (.Regidx 2) (.Regidx 13) 24 .x13 id rfl ok78 (e.readAligned _ _ ok78) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p78_2)) value78 put13 rfl (by decide) rfl
  have r78 : Recorded c (event c.base 78 (some (c.frame+24,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p78_2]; rfl
  have p79_2 : m79.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m79,m78,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok79 : c.access (c.frame+32) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value79 : loadWord p m79 (c.frame+32) = c.a.topic := by
    rw [readView]; exact h.saved.topic
  let m80 := advanceRegister c.base 79 m79 .x14 (c.a.topic)
  obtain ⟨h79,l80⟩ := l79.load (j:=80) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.topic) e
    (.Regidx 2) (.Regidx 14) 32 .x14 id rfl ok79 (e.readAligned _ _ ok79) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p79_2)) value79 put14 rfl (by decide) rfl
  have r79 : Recorded c (event c.base 79 (some (c.frame+32,8))) m79 m80 := by
    apply h79.recorded
    change event c.base 79 ((m79.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p79_2]; rfl
  have p80_2 : m80.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m80,m79,m78,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok80 : c.access (c.frame+56) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
  have value80 : loadWord p m80 (c.frame+56) = word (deficit c.a.q) := by
    rw [readView]; exact h.saved.degree
  let m81 := advanceRegister c.base 80 m80 .x15 (word (deficit c.a.q))
  obtain ⟨h80,l81⟩ := l80.load (j:=81) (ptr:=c.frame) (a:=c.frame+56) (word:=word (deficit c.a.q)) e
    (.Regidx 2) (.Regidx 15) 56 .x15 id rfl ok80 (e.readAligned _ _ ok80) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p80_2)) value80 put15 rfl (by decide) rfl
  have r80 : Recorded c (event c.base 80 (some (c.frame+56,8))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p80_2]; rfl
  have p81_2 : m81.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok81 : c.access (c.frame+72) 8 := (.inl ⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))⟩)
  have value81 : loadWord p m81 (c.frame+72) = word (pool c.a.q).length := by
    rw [readView]; exact size
  let m82 := advanceRegister c.base 81 m81 .x5 (word (pool c.a.q).length)
  obtain ⟨h81,l82⟩ := l81.load (j:=82) (ptr:=c.frame) (a:=c.frame+72) (word:=word (pool c.a.q).length) e
    (.Regidx 2) (.Regidx 5) 72 .x5 id rfl ok81 (e.readAligned _ _ ok81) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p81_2)) value81 put5 rfl (by decide) rfl
  have r81 : Recorded c (event c.base 81 (some (c.frame+72,8))) m81 m82 := by
    apply h81.recorded
    change event c.base 81 ((m81.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p81_2]; rfl
  have lhs : m82.regs.get? .x5 = some (word (pool c.a.q).length) := advance_known _ _ _ _ _ (by decide)
  have rhs : m82.regs.get? .x15 = some (word (deficit c.a.q)) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have run := (stepBranch (j:=84) (k:=83) e l82 8 (.Regidx 5) (.Regidx 15)
    .BGEU (word (pool c.a.q).length) (word (deficit c.a.q)) rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans lhs)) (reg15 _ _ ((prepare_read (by decide)).trans rhs))).1
  rw [carry,fits,degreeFit] at run
  by_cases lt : (pool c.a.q).length < (deficit c.a.q)
  · rw [if_pos lt]
    rw [if_neg (by simp [Nat.not_le.mpr lt])] at run
    obtain ⟨edge,l83⟩ := l82.fall (j:=83) e rfl run
    let m83 := proceed c.base 82 m82
    have r82 : Recorded c (event c.base 82) m82 m83 := edge.recorded rfl
    have p83_5 : m83.regs.get? .x5 = some (word (pool c.a.q).length) := by
      simp (disch := decide) only [m83,advance_known,advance_other,store_other,redirected,proceeded,proceeded,lhs]
    have ex83 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 83 m83) _ (.Regidx 5) (.Regidx 15) .ADDI (word (pool c.a.q).length) 0
      (reg5 _ _ ((prepare_read (by decide)).trans p83_5)) (put15 _ _)
    have same83 : BehaviourPenalty.RISCV64.immediateResult .ADDI (word (pool c.a.q).length) 0 = word (pool c.a.q).length := by
      change word (pool c.a.q).length + 0#64 = _
      simp
    rw [same83] at ex83
    let m84 := advanceRegister c.base 83 m83 .x15 (word (pool c.a.q).length)
    obtain ⟨h83,l84⟩ := l83.writeReg (j:=84) e .x15 (word (pool c.a.q).length) rfl (by decide) rfl ex83
    have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
    refine ⟨m84,(r75 (r76 (r77 (r78 (r79 (r80 (r81 (r82 (r83 (.done _)))))))))),⟨⟨⟨l84.stable,h.frame,h.saved⟩,l84.pc,?_⟩,?_,?_,?_,?_,?_,?_,data⟩⟩
    all_goals simp (disch := decide) only [m84,m83,m82,m81,m80,m79,m78,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id,limit,Nat.min_eq_left (Nat.le_of_lt lt)]
  · rw [if_neg lt]
    have ge := Nat.le_of_not_lt lt
    rw [if_pos (by simp [ge])] at run
    obtain ⟨edge,l84⟩ := l82.taken (j:=84) e run
    refine ⟨_,(r75 (r76 (r77 (r78 (r79 (r80 (r81 (edge.recorded (data:=none) rfl (.done _))))))))),⟨⟨⟨l84.stable,h.frame,h.saved⟩,l84.pc,?_⟩,?_,?_,?_,?_,?_,?_,data⟩⟩
    all_goals simp (disch := decide) only [m82,m81,m80,m79,m78,m77,m76,m75,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id,limit,Nat.min_eq_right ge]

end Libp2p.FanoutMaintain.RISCV64
