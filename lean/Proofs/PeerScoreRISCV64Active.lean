import Proofs.PeerScoreRISCV64Quanta
import Proofs.PeerScoreRISCV64Contribution
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


def meshEvents (c : Call) (i : Nat) :=
  quantaEvents c i ++ timeEvents c i ++
  ([event c.base 80 (some (c.a.params i + 88,8)),event c.base 81] ++
   if (c.a.q.topic i).activation < age c.a.q (c.a.q.topic i) then meshBranchEvents c i else [])

theorem meshValue (e : Boundary c p s) (l : Live c p s t 61) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (r23 : t.regs.get? .x23 = some (c.a.cell i))
    (r21 : t.regs.get? .x21 = some c.a.q.now)
    (member : (c.a.q.topic i).membership &&& 2 ≠ 0) (zero : f 1 = 0) :
    ∃ u g, Segment c.base c.caller t f (meshEvents c i) u g ∧ Live c p s u 91 ∧
      Temporaries t u ∧ g 0 = f 0 ∧ g 1 = mesh .riscv64 c.a.q (c.a.q.topic i) := by
  obtain ⟨a,r1,l1,k1,age6,quot⟩ := readQuanta e l h f hi r22 r23 r21
  obtain ⟨b,y,r2,l2,k2,v2,time⟩ := applyTime e l1 (h.later k1.mem) f hi
    ((k1.gpr .x22 (by decide) (by decide)).trans r22) quot zero
  have keep := k1.trans k2.temps
  obtain ⟨u,g,r3,l3,k3,v3,ans⟩ := applyActivation e l2 (h.later keep.mem) y hi
    ((keep.gpr .x22 (by decide) (by decide)).trans r22)
    ((keep.gpr .x23 (by decide) (by decide)).trans r23)
    ((k2.gpr .x6 (by decide) (by decide)).trans age6) member time
  exact ⟨u,g,(r1.append r2).append r3,l3,keep.trans k3,v3.trans v2,ans⟩

def testEvents (c : Call) (i : Nat) :=
  [event c.base 57,event c.base 58 (some (c.a.cell i + 0,8)),event c.base 59,event c.base 60]

theorem testMembership (e : Boundary c p s) (l : Live c p s t 57) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (r23 : t.regs.get? .x23 = some (c.a.cell i)) :
    ∃ u, Segment c.base c.caller t f (testEvents c i) u (setD f 1 0) ∧
      Live c p s u (if (c.a.q.topic i).membership &&& 2 = 0 then 91 else 61) ∧ Temporaries t u := by
  obtain ⟨a,r1,l1,k1⟩ := l.move (j:=58) e f .subtotal (.Regidx 0) 0 rfl rfl rfl rfl
  let g := setD f 1 0
  have field : loadWord p s (c.a.cell i + word 0) = (c.a.q.topic i).membership := by
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero]
    exact (e.inputs.topic i hi).membership
  obtain ⟨b,r2,l2,k2,flags⟩ := ld58 e l1 g ((k1.gpr .x23 (by decide)).trans r23)
    ((h.cell e hi 0 (by decide) (by decide) field).later k1)
  let bits := (c.a.q.topic i).membership &&& 2
  obtain ⟨d,r3,l3,k3,mask⟩ := l2.assign (j:=60) e g .x5 bits rfl
    (by decide) (by decide) rfl rfl (fun z => integer_run z _
      (ShellSize.RISCV64.execute_andi _ _ (.Regidx 5) (.Regidx 5) 2 (c.a.q.topic i).membership
        (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans flags)) (IdxFind.RISCV64.put5 _ _)))
  obtain ⟨u,r4,l4,k4⟩ := branchSegment (j:=91) (k:=61) e l3 g 124 (.Regidx 5) (.Regidx 0) .BEQ bits 0
    rfl rfl rfl (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans mask)) rfl rfl
  simp only [BehaviourPenalty.RISCV64.branchTaken,beq_iff_eq] at l4
  exact ⟨u,((r1.append r2).append r3).append r4,l4,
    ((k1.thenChange k2).temps (by decide)).trans ((k3.later k4).temps (by decide))⟩

def activeEvents (c : Call) (i : Nat) :=
  testEvents c i ++ (if (c.a.q.topic i).membership &&& 2 = 0 then [] else meshEvents c i) ++
  contributionEvents c i

theorem activeTopic (e : Boundary c p s) (l : Live c p s t 57) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (active : Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring)
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (r23 : t.regs.get? .x23 = some (c.a.cell i))
    (r21 : t.regs.get? .x21 = some c.a.q.now) :
    ∃ u g, Segment c.base c.caller t f (activeEvents c i) u g ∧ Live c p s u 107 ∧
      Temporaries t u ∧ g 0 = topicStep .riscv64 c.a.q i (f 0) := by
  obtain ⟨a,r1,l1,k1⟩ := testMembership e l h f hi r23
  let y := setD f 1 0
  have pa := (k1.gpr .x22 (by decide) (by decide)).trans r22
  have ca := (k1.gpr .x23 (by decide) (by decide)).trans r23
  unfold activeEvents
  by_cases member : (c.a.q.topic i).membership &&& 2 = 0
  · rw [if_pos member] at l1 ⊢
    have init : y 1 = mesh .riscv64 c.a.q (c.a.q.topic i) := by
      simp only [mesh,if_pos member]
      rfl
    obtain ⟨u,g,r2,l2,k2,res⟩ := finishTopic e l1 (h.later k1.mem) y hi active pa ca init
    rw [List.append_nil]
    exact ⟨u,g,r1.append r2,l2,k1.trans k2.scratch.temps,res⟩
  · rw [if_neg member] at l1 ⊢
    obtain ⟨b,z,r2,l2,k2,total,subt⟩ := meshValue e l1 (h.later k1.mem) y hi pa ca
      ((k1.gpr .x21 (by decide) (by decide)).trans r21) member rfl
    have keep := k1.trans k2
    obtain ⟨u,g,r3,l3,k3,res⟩ := finishTopic e l2 (h.later keep.mem) z hi active
      ((k2.gpr .x22 (by decide) (by decide)).trans pa)
      ((k2.gpr .x23 (by decide) (by decide)).trans ca) subt
    rw [total] at res
    exact ⟨u,g,(r1.append r2).append r3,l3,keep.trans k3.scratch.temps,res⟩

end Libp2p.PeerScore.RISCV64
