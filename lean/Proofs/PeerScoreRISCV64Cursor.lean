import Proofs.PeerScoreRISCV64Headers
import Proofs.PeerScoreRISCV64Context
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



variable {i : Nat} {r : Register}

theorem Frame.change (a : Frame c p s t) (k : Changed t u r) (sp : Register.x2 ≠ r) :
    Frame c p s u := a.mem k.mem (k.gpr .x2 (by decide) sp)

theorem Context.change (a : Context c t) (k : Changed t u r) (ne : r ∉ [Register.x9,.x21,.x24,.x25]) :
    Context c u := by
  simp at ne
  exact ⟨(k.gpr .x9 (by decide) (Ne.symm ne.1)).trans a.peer,
    (k.gpr .x21 (by decide) (Ne.symm ne.2.1)).trans a.now,
    (k.gpr .x24 (by decide) (Ne.symm ne.2.2.1)).trans a.output,
    (k.gpr .x25 (by decide) (Ne.symm ne.2.2.2)).trans a.state⟩

theorem Cursor.change (a : Cursor c t i) (k : Changed t u r)
    (ne : r ∉ [Register.x18,.x19,.x20,.x9,.x21,.x24,.x25]) : Cursor c u i := by
  simp at ne
  exact ⟨a.toContext.change k (by simpa using ne.2.2.2),
    (k.gpr .x18 (by decide) (Ne.symm ne.1)).trans a.index,
    (k.gpr .x19 (by decide) (Ne.symm ne.2.1)).trans a.topic,
    (k.gpr .x20 (by decide) (Ne.symm ne.2.2.1)).trans a.limit⟩

def advanceEvents (c : Call) := [event c.base 107,event c.base 108]

theorem nextTopic (e : Boundary c p s) (l : Live c p s t 107) (fr : Frame c p s t)
    (f : File) (cur : Cursor c t i) :
    ∃ u, Segment c.base c.caller t f (advanceEvents c) u f ∧ Live c p s u 32 ∧
      Frame c p s u ∧ Cursor c u (i+1) := by
  obtain ⟨a,r1,l1,k1,ix⟩ := l.assign (j:=108) e f .x19 (word i + 1#64) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _
      (Observed.RISCV64.execute_addi _ _ (.Regidx 19) (.Regidx 19) 1 (word i)
        (YamuxEmit.RISCV64.reg19 _ _ ((prepare_read (by decide)).trans cur.topic))
        (YamuxEmit.RISCV64.put19 _ _)))
  obtain ⟨edge,l2⟩ := stepJump (j:=32) e l1 2096848 rfl rfl
  have jump : Segment c.base c.caller a f [event c.base 108] (redirect c.base 108 32 a) f :=
    edge f (.done _ _)
  have keep : Preserves a (redirect c.base 108 32 a) :=
    ⟨rfl,fun r hr => redirected _ _ _ _ r hr.1 hr.2.1⟩
  have both := k1.later keep
  refine ⟨_,r1.append jump,l2,fr.change both (by decide),cur.toContext.change both (by decide),
    (both.gpr .x18 (by decide) (by decide)).trans cur.index,?_,
    (both.gpr .x20 (by decide) (by decide)).trans cur.limit⟩
  rw [word,BitVec.ofNat_add]
  exact (keep.gpr .x19 (by decide)).trans ix

theorem loopTest (e : Boundary c p s) (l : Live c p s t 32) (fr : Frame c p s t)
    (f : File) (cur : Cursor c t i) (hi : i ≤ c.a.q.topicCount) :
    ∃ u, Segment c.base c.caller t f [event c.base 32] u f ∧
      Live c p s u (if i < c.a.q.topicCount then 33 else 109) ∧ Frame c p s u ∧ Cursor c u i := by
  have step := branchSegment (j:=109) (k:=33) e l f 308 (.Regidx 19) (.Regidx 20) .BGEU
    (word i) (word c.a.q.topicCount) rfl rfl rfl
    (YamuxEmit.RISCV64.reg19 _ _ ((prepare_read (by decide)).trans cur.topic))
    (YamuxEmit.RISCV64.reg20 _ _ ((prepare_read (by decide)).trans cur.limit)) rfl
  have bound := e.geometry.topics.countBound
  unfold TopicAt.maxTopics at bound
  have lt : word i < word c.a.q.topicCount ↔ i < c.a.q.topicCount := by
    rw [BitVec.lt_def,wordExact _ (by omega),wordExact _ (by omega)]
  rw [ScoreMeshLeave.RISCV64.rangeTest] at step
  obtain ⟨u,run,live,keep⟩ := step
  refine ⟨u,run,?_,fr.temps keep.scratch.temps,cur.temps keep.scratch.temps⟩
  by_cases more : i < c.a.q.topicCount <;>
    simp only [lt,more,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_true,if_false] at live ⊢ <;> exact live

end Libp2p.PeerScore.RISCV64
