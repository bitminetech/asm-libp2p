import Proofs.PeerScoreRISCV64Integer
import Proofs.PeerScoreRISCV64Caps
import Proofs.PeerScoreRISCV64Deficit
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


theorem applyActivation (e : Boundary c p s) (l : Live c p s t 80) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (r23 : t.regs.get? .x23 = some (c.a.cell i))
    (r6 : t.regs.get? .x6 = some (age c.a.q (c.a.q.topic i)))
    (member : (c.a.q.topic i).membership &&& 2 ≠ 0)
    (time : f 1 = timeInMesh .riscv64 c.a.q (c.a.q.topic i)) :
    ∃ u g, Segment c.base c.caller t f
        ([event c.base 80 (some (c.a.params i + 88,8)),event c.base 81] ++
          if (c.a.q.topic i).activation < age c.a.q (c.a.q.topic i) then meshBranchEvents c i else []) u g ∧
      Live c p s u 91 ∧ Temporaries t u ∧ g 0 = f 0 ∧
      g 1 = mesh .riscv64 c.a.q (c.a.q.topic i) := by
  obtain ⟨a,r1,l1,k1,activation⟩ := ld80 e l f r22
    (h.params e hi 88 (by decide) (by decide) (e.inputs.topic i hi).activation)
  obtain ⟨b,r2,l2,k2⟩ := ge81 e l1 f activation ((k1.gpr .x6 (by decide) (by decide)).trans r6)
  have keep := (k1.later k2).temps (by decide)
  by_cases active : (c.a.q.topic i).activation < age c.a.q (c.a.q.topic i)
  · rw [if_pos active] at l2 ⊢
    obtain ⟨u,g,r3,l3,k3,x,y⟩ := applyDeficit e l2 (h.later keep.mem) f hi
      ((keep.gpr .x23 (by decide) (by decide)).trans r23)
      ((keep.gpr .x22 (by decide) (by decide)).trans r22) member active time
    exact ⟨u,g,(r1.append r2).append r3,l3,keep.trans (k3.temps (by decide)),x,y⟩
  · rw [if_neg active] at l2 ⊢
    refine ⟨b,f,r1.append r2,l2,keep,rfl,?_⟩
    simp only [mesh,if_neg member,active,false_and,if_false,time]

def divisor (x : Word) := if x = 0 then 1 else x

theorem divisorNZ (x : Word) : divisor x ≠ 0 := by
  unfold divisor
  split
  · decide
  · assumption

theorem fixQuantum (e : Boundary c p s) (l : Live c p s t 64) (f : File) {x y : Word}
    (r6 : t.regs.get? .x6 = some x) (r7 : t.regs.get? .x7 = some y) :
    ∃ u, Segment c.base c.caller t f
        (event c.base 64 :: (if y = 0 then [event c.base 65] else [])) u f ∧
      Live c p s u 66 ∧ Changed t u .x7 ∧ u.regs.get? .x6 = some x ∧
      u.regs.get? .x7 = some (divisor y) := by
  obtain ⟨a,r1,l1,k1⟩ := branchSegment (j:=66) (k:=65) e l f 8 (.Regidx 7) (.Regidx 0) .BNE y 0
    rfl rfl rfl (IdxFind.RISCV64.reg7 _ _ ((prepare_read (by decide)).trans r7)) rfl rfl
  by_cases hy : y = 0
  · subst y
    change Live c p s a 65 at l1
    obtain ⟨b,r2,l2,k2,y1⟩ := l1.assign (j:=66) e f .x7 (1#64) rfl (by decide) (by decide) rfl rfl
      (fun g => integer_run g _ (Observed.RISCV64.execute_addi _ _ (.Regidx 0) (.Regidx 7) 1 0 rfl
        (IdxFind.RISCV64.put7 _ _)))
    have keep := k1.thenChange k2
    exact ⟨b,r1.append r2,l2,keep,(keep.gpr .x6 (by decide) (by decide)).trans r6,y1⟩
  · simp only [BehaviourPenalty.RISCV64.branchTaken,bne_iff_ne,if_pos hy,if_true,if_neg hy,divisor] at l1 ⊢
    exact ⟨a,r1,l1,⟨k1.mem,fun r hr _ => k1.gpr r hr⟩,
      (k1.gpr .x6 (by decide)).trans r6,(k1.gpr .x7 (by decide)).trans r7⟩

def quantaEvents (c : Call) (i : Nat) :=
  [event c.base 61 (some (c.a.cell i + 8,8)),event c.base 62,
   event c.base 63 (some (c.a.params i + 16,8))] ++
  (event c.base 64 :: (if (c.a.q.topic i).quantum = 0 then [event c.base 65] else [])) ++ [event c.base 66]

theorem readQuanta (e : Boundary c p s) (l : Live c p s t 61) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (r23 : t.regs.get? .x23 = some (c.a.cell i))
    (r21 : t.regs.get? .x21 = some c.a.q.now) :
    ∃ u, Segment c.base c.caller t f (quantaEvents c i) u f ∧ Live c p s u 67 ∧ Temporaries t u ∧
      u.regs.get? .x6 = some (age c.a.q (c.a.q.topic i)) ∧
      u.regs.get? .x28 = some (quanta c.a.q (c.a.q.topic i)) := by
  let topic := c.a.q.topic i
  have data := e.inputs.topic i hi
  obtain ⟨a,r1,l1,k1,graft⟩ := ld61 e l f r23 (h.cell e hi 8 (by decide) (by decide) data.graft)
  obtain ⟨b,r2,l2,k2,elapsed⟩ := l1.assign (j:=63) e f .x6 (age c.a.q topic) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _
      (Observed.RISCV64.execute_sub _ _ (.Regidx 6) (.Regidx 21) (.Regidx 6) c.a.q.now topic.graft
        (YamuxEmit.RISCV64.reg21 _ _ ((prepare_read (by decide)).trans
          ((k1.gpr .x21 (by decide) (by decide)).trans r21)))
        (IdxFind.RISCV64.reg6 _ _ ((prepare_read (by decide)).trans graft)) (IdxFind.RISCV64.put6 _ _)))
  have keep := (k1.temps (by decide)).trans (k2.temps (by decide))
  obtain ⟨d,r3,l3,k3,quantum⟩ := ld63 e l2 f ((keep.gpr .x22 (by decide) (by decide)).trans r22)
    ((h.later keep.mem).params e hi 16 (by decide) (by decide) data.quantum)
  obtain ⟨v,r4,l4,k4,age6,div7⟩ := fixQuantum e l3 f
    ((k3.gpr .x6 (by decide) (by decide)).trans elapsed) quantum
  obtain ⟨u,r5,l5,k5,result⟩ := l4.assign (j:=67) e f .x28 (quanta c.a.q topic) rfl
    (by decide) (by decide) rfl rfl (fun g => integer_run g _
      (divide _ _ (.Regidx 6) (.Regidx 7) (.Regidx 28) (age c.a.q topic) _ (divisorNZ topic.quantum)
        (IdxFind.RISCV64.reg6 _ _ ((prepare_read (by decide)).trans age6))
        (IdxFind.RISCV64.reg7 _ _ ((prepare_read (by decide)).trans div7)) (IdxFind.RISCV64.put28 _ _)))
  exact ⟨u,(((r1.append r2).append r3).append r4).append r5,l5,
    ((keep.trans (k3.temps (by decide))).trans (k4.temps (by decide))).trans (k5.temps (by decide)),
    (k5.gpr .x6 (by decide) (by decide)).trans age6,result⟩

end Libp2p.PeerScore.RISCV64
