import Proofs.PeerDownRISCV64Clean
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




theorem disabled (e : Boundary c p s) (l48 : Live c p s t 48)
    (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.a.state) (req : t.regs.get? .x11 = some c.a.request) (peer : t.regs.get? .x12 = some c.a.peer)
    (old : Original c.a (loadWord p t)) (off : c.a.q.departure.scoring = 0) :
    ∃ u, Segment c.base c.caller t (disabledEvents c) u ∧ Live c p s u 64 ∧
      u.mem = t.mem ∧ controls u = controls t ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.a.state ∧ u.regs.get? .x11 = some c.a.request ∧ u.regs.get? .x12 = some c.a.peer := by
  let m48 := t
  have p48_10 : m48.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have ok48 : c.readable (c.a.state+920) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (.inl rfl)))))⟩
  have value48 : loadWord p m48 (c.a.state+920) = c.a.q.departure.scoring := by
    exact old.scoring
  let m49 := advanceRegister c.base 48 m48 .x5 (c.a.q.departure.scoring)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.a.state) (a:=c.a.state+920) (word:=c.a.q.departure.scoring) e
    (.Regidx 10) (.Regidx 5) 920 .x5 id rfl ok48 (e.aligned _ ok48) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p48_10)) value48 put5 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.a.state+920,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x10).map fun a => (a+920#64,8)) = _
    rw [p48_10]; rfl
  have p49_10 : m49.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have ok49 : c.readable (c.a.state+984) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (.inr (.inl rfl))))))⟩
  have value49 : loadWord p m49 (c.a.state+984) = c.a.q.retention := by
    exact old.retention
  let m50 := advanceRegister c.base 49 m49 .x6 (c.a.q.retention)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=c.a.state) (a:=c.a.state+984) (word:=c.a.q.retention) e
    (.Regidx 10) (.Regidx 6) 984 .x6 id rfl ok49 (e.aligned _ ok49) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p49_10)) value49 put6 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (c.a.state+984,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x10).map fun a => (a+984#64,8)) = _
    rw [p49_10]; rfl
  have branch50 : m50.regs.get? .x5 = some (c.a.q.departure.scoring) := by
    simp (disch := decide) only [m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have run50 := (stepBranch (j:=64) (k:=51) e l50 56 (.Regidx 5) (.Regidx 0)
    .BEQ c.a.q.departure.scoring 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch50)) rfl).1
  have cond50 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.a.q.departure.scoring 0#64 = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,off] <;> exact off
  rw [cond50,if_pos rfl] at run50
  let m51 := redirect c.base 50 64 m50
  obtain ⟨edge50,l51⟩ := l50.taken (j:=64) e run50
  have r50 : Recorded c (event c.base 50) m50 m51 := edge50.recorded rfl
  refine ⟨m51,(r48 (r49 (r50 (.done _)))),l51,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m51,m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]


theorem expired (e : Boundary c p s) (l48 : Live c p s t 48)
    (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.a.state) (req : t.regs.get? .x11 = some c.a.request) (peer : t.regs.get? .x12 = some c.a.peer)
    (old : Original c.a (loadWord p t)) (on : c.a.q.departure.scoring ≠ 0) (off : c.a.q.retention = 0) :
    ∃ u, Segment c.base c.caller t (expiredEvents c) u ∧ Live c p s u 64 ∧
      u.mem = t.mem ∧ controls u = controls t ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.a.state ∧ u.regs.get? .x11 = some c.a.request ∧ u.regs.get? .x12 = some c.a.peer := by
  let m48 := t
  have p48_10 : m48.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have ok48 : c.readable (c.a.state+920) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (.inl rfl)))))⟩
  have value48 : loadWord p m48 (c.a.state+920) = c.a.q.departure.scoring := by
    exact old.scoring
  let m49 := advanceRegister c.base 48 m48 .x5 (c.a.q.departure.scoring)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.a.state) (a:=c.a.state+920) (word:=c.a.q.departure.scoring) e
    (.Regidx 10) (.Regidx 5) 920 .x5 id rfl ok48 (e.aligned _ ok48) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p48_10)) value48 put5 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.a.state+920,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x10).map fun a => (a+920#64,8)) = _
    rw [p48_10]; rfl
  have p49_10 : m49.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have ok49 : c.readable (c.a.state+984) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (.inr (.inl rfl))))))⟩
  have value49 : loadWord p m49 (c.a.state+984) = c.a.q.retention := by
    exact old.retention
  let m50 := advanceRegister c.base 49 m49 .x6 (c.a.q.retention)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=c.a.state) (a:=c.a.state+984) (word:=c.a.q.retention) e
    (.Regidx 10) (.Regidx 6) 984 .x6 id rfl ok49 (e.aligned _ ok49) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p49_10)) value49 put6 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (c.a.state+984,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x10).map fun a => (a+984#64,8)) = _
    rw [p49_10]; rfl
  have branch50 : m50.regs.get? .x5 = some (c.a.q.departure.scoring) := by
    simp (disch := decide) only [m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have run50 := (stepBranch (j:=64) (k:=51) e l50 56 (.Regidx 5) (.Regidx 0)
    .BEQ c.a.q.departure.scoring 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch50)) rfl).1
  have cond50 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.a.q.departure.scoring 0#64 = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,on] <;> exact on
  rw [cond50,if_neg (by decide)] at run50
  let m51 := proceed c.base 50 m50
  obtain ⟨edge50,l51⟩ := l50.fall (j:=51) e rfl run50
  have r50 : Recorded c (event c.base 50) m50 m51 := edge50.recorded rfl
  have branch51 : m51.regs.get? .x6 = some (c.a.q.retention) := by
    simp (disch := decide) only [m51,m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have run51 := (stepBranch (j:=64) (k:=52) e l51 52 (.Regidx 6) (.Regidx 0)
    .BEQ c.a.q.retention 0#64 rfl rfl rfl (reg6 _ _ ((prepare_read (by decide)).trans branch51)) rfl).1
  have cond51 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.a.q.retention 0#64 = true := by
    simp [BehaviourPenalty.RISCV64.branchTaken,off] <;> exact off
  rw [cond51,if_pos rfl] at run51
  let m52 := redirect c.base 51 64 m51
  obtain ⟨edge51,l52⟩ := l51.taken (j:=64) e run51
  have r51 : Recorded c (event c.base 51) m51 m52 := edge51.recorded rfl
  refine ⟨m52,(r48 (r49 (r50 (r51 (.done _))))),l52,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m52,m51,m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]


theorem preserve (e : Boundary c p s) (l48 : Live c p s t 48)
    (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.a.state) (req : t.regs.get? .x11 = some c.a.request) (peer : t.regs.get? .x12 = some c.a.peer)
    (old : Original c.a (loadWord p t)) (on : c.a.q.departure.scoring ≠ 0) (keep : c.a.q.retention ≠ 0) :
    ∃ u, Segment c.base c.caller t (preserveEvents c) u ∧ Live c p s u 52 ∧
      u.mem = t.mem ∧ controls u = controls t ∧ u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x11 = some c.a.request ∧ u.regs.get? .x12 = some c.a.peer ∧ u.regs.get? .x6 = some c.a.q.retention := by
  let m48 := t
  have p48_10 : m48.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have ok48 : c.readable (c.a.state+920) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (.inl rfl)))))⟩
  have value48 : loadWord p m48 (c.a.state+920) = c.a.q.departure.scoring := by
    exact old.scoring
  let m49 := advanceRegister c.base 48 m48 .x5 (c.a.q.departure.scoring)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.a.state) (a:=c.a.state+920) (word:=c.a.q.departure.scoring) e
    (.Regidx 10) (.Regidx 5) 920 .x5 id rfl ok48 (e.aligned _ ok48) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p48_10)) value48 put5 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.a.state+920,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x10).map fun a => (a+920#64,8)) = _
    rw [p48_10]; rfl
  have p49_10 : m49.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have ok49 : c.readable (c.a.state+984) 8 := ⟨rfl,(.inr (.inl (.inr (.inr (.inr (.inl rfl))))))⟩
  have value49 : loadWord p m49 (c.a.state+984) = c.a.q.retention := by
    exact old.retention
  let m50 := advanceRegister c.base 49 m49 .x6 (c.a.q.retention)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=c.a.state) (a:=c.a.state+984) (word:=c.a.q.retention) e
    (.Regidx 10) (.Regidx 6) 984 .x6 id rfl ok49 (e.aligned _ ok49) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p49_10)) value49 put6 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (c.a.state+984,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x10).map fun a => (a+984#64,8)) = _
    rw [p49_10]; rfl
  have branch50 : m50.regs.get? .x5 = some (c.a.q.departure.scoring) := by
    simp (disch := decide) only [m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have run50 := (stepBranch (j:=64) (k:=51) e l50 56 (.Regidx 5) (.Regidx 0)
    .BEQ c.a.q.departure.scoring 0#64 rfl rfl rfl (reg5 _ _ ((prepare_read (by decide)).trans branch50)) rfl).1
  have cond50 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.a.q.departure.scoring 0#64 = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,on] <;> exact on
  rw [cond50,if_neg (by decide)] at run50
  let m51 := proceed c.base 50 m50
  obtain ⟨edge50,l51⟩ := l50.fall (j:=51) e rfl run50
  have r50 : Recorded c (event c.base 50) m50 m51 := edge50.recorded rfl
  have branch51 : m51.regs.get? .x6 = some (c.a.q.retention) := by
    simp (disch := decide) only [m51,m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,state]
  have run51 := (stepBranch (j:=64) (k:=52) e l51 52 (.Regidx 6) (.Regidx 0)
    .BEQ c.a.q.retention 0#64 rfl rfl rfl (reg6 _ _ ((prepare_read (by decide)).trans branch51)) rfl).1
  have cond51 : BehaviourPenalty.RISCV64.branchTaken .BEQ c.a.q.retention 0#64 = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,keep] <;> exact keep
  rw [cond51,if_neg (by decide)] at run51
  let m52 := proceed c.base 51 m51
  obtain ⟨edge51,l52⟩ := l51.fall (j:=52) e rfl run51
  have r51 : Recorded c (event c.base 51) m51 m52 := edge51.recorded rfl
  refine ⟨m52,(r48 (r49 (r50 (r51 (.done _))))),l52,rfl,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m52,m51,m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,sp,state,req,peer]


end Libp2p.PeerDown.RISCV64
