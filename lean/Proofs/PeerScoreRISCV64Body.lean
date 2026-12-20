import Proofs.PeerScoreRISCV64Cursor
import Proofs.PeerScoreRISCV64Active
import Proofs.PeerScoreRISCV64CallParams
import Proofs.PeerScoreRISCV64CallPeerTopicAt
import Proofs.PeerScoreRISCV64PairRead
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



variable {i : Nat}

def lookupEvents (c : Call) := [event c.base 39 (some (c.frame + word 152,8)),event c.base 40]

theorem lookupBranch (e : Boundary c p s) (l : Live c p s t 39) (fr : Frame c p s t)
    (f : File) (cur : Cursor c t i) {tmp result : Word} (slot : slotValue c p t 152 = result)
    (temp : t.regs.get? .x14 = some tmp) :
    ∃ u, Segment c.base c.caller t f (lookupEvents c) u f ∧
      Live c p s u (if result = 0 then 107 else 41) ∧ Frame c p s u ∧ Cursor c u i ∧
      u.regs.get? .x10 = some result ∧ u.regs.get? .x14 = some tmp := by
  obtain ⟨a,r1,l1,k1,x⟩ := l.slotLoad (b:=40) e f fr.sp (.Regidx 10) .x10 (fun v => v)
    152 152 (by decide) (by decide) rfl rfl IdxFind.RISCV64.put10 rfl (by decide) (by decide) rfl
  have known := x.trans (congrArg some slot)
  obtain ⟨u,r2,l2,k2⟩ := branchSegment (j:=107) (k:=41) e l1 f 268 (.Regidx 10) (.Regidx 0) .BEQ
    result 0 rfl rfl rfl (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans known)) rfl rfl
  simp only [BehaviourPenalty.RISCV64.branchTaken,beq_iff_eq] at l2
  have keep := k1.later k2
  exact ⟨u,r1.append r2,l2,fr.change keep (by decide),cur.change keep (by decide),
    (k2.gpr .x10 (by decide)).trans known,(keep.gpr .x14 (by decide) (by decide)).trans temp⟩

def bodyEvents (c : Call) (i : Nat) :=
  paramPath c i ++ lookupEvents c ++
    if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then
      pairPath c ++ pairReadEvents c ++ activeEvents c i else []

theorem body (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 33) (fr : Frame c p s t)
    (f : File) (cur : Cursor c t i) (hi : i < c.a.q.topicCount) :
    ∃ u g, Path c t f (bodyEvents c i) u g ∧ Live c p s u 107 ∧ Frame c p s u ∧
      Cursor c u i ∧ g 0 = topicStep .riscv64 c.a.q i (f 0) := by
  obtain ⟨a,r1,l1,k1,c1,slot,tmp,v⟩ := callParams e lib l fr f cur hi
  obtain ⟨b,r2,l2,k2,c2,result,temp⟩ := lookupBranch e l1 k1 f c1 slot v
  have start := r1.append (.localSteps r2)
  unfold bodyEvents
  by_cases active : Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring
  · have pos : word (Params.paramsOffset c.a.table i) ≠ 0 := by
      obtain ⟨pos,fit,_⟩ := Params.paramsBounds e.geometry.topics hi
      have small := e.geometry.stateRange
      intro eq
      have zero := congrArg BitVec.toNat eq
      rw [wordExact _ (by omega)] at zero
      change _ = 0 at zero
      omega
    simp only [if_pos active,if_neg pos] at l2 result ⊢
    obtain ⟨d,r3,l3,k3,c3,cell,par,topic,spill⟩ := callPeerTopicAt e lib l2 k2 f c2 hi result temp
    obtain ⟨m,r4,l4,k4,c4,p22,p23⟩ := pairRead e l3 k3 f c3 par cell topic spill
    obtain ⟨u,g,r5,l5,k5,score⟩ := activeTopic e l4 k4.same f hi active p22 p23 c4.now
    exact ⟨u,g,start.append ((r3.append (.localSteps r4)).append (.localSteps r5)),
      l5,k4.temps k5,c4.temps k5,score⟩
  · simp only [if_neg active,if_true,List.append_nil,topicStep] at l2 ⊢
    exact ⟨b,f,start,l2,k2,c2,rfl⟩

end Libp2p.PeerScore.RISCV64
