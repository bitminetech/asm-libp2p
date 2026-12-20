import Proofs.PeerScoreRISCV64Topics
import Proofs.PeerScoreRISCV64Begin
import Proofs.PeerScoreRISCV64CallIpCount
import Proofs.PeerScoreRISCV64Colocation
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



def saveTotalEvents (c : Call) := [event c.base 125 (some (c.frame + 112,8))]

theorem saveTotal (e : Boundary c p s) (l : Live c p s t 125) (fr : Frame c p s t)
    (f : File) (cur : Context c t) :
    ∃ u, Segment c.base c.caller t f (saveTotalEvents c) u f ∧ Live c p s u 126 ∧
      Frame c p s u ∧ Context c u ∧ slotValue c p u 112 = f 0 := by
  obtain ⟨edge,live⟩ := l.storeD (j:=126) f e 0 (.Regidx 2) 112 rfl
    (.inl (c.localAt 112 (by decide) (by decide))) (e.slotAligned 112 (by decide)) (ptr:=c.frame)
    rfl (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans fr.sp)) rfl rfl
  let u := storeAdvanced p c.base 125 t (c.frame + 112) (f 0)
  have written : WriteSlot c p t u 112 (f 0) := ⟨by decide,by decide,rfl⟩
  have keep (r : Register) (h : integer r) : u.regs.get? r = t.regs.get? r :=
    store_other _ _ _ _ _ _ _ h.1 h.2.1
  have ev : observe c.base (siteAt 125) t = event c.base 125 (some (c.frame + 112,8)) := by
    change (⟨_,_,(t.regs.get? .x2).map fun v => (v + 112,8)⟩ : Observation) = _
    rw [fr.sp];rfl
  refine ⟨u,?_,live,fr.scratch e written (by decide) (keep _ (by decide)),
    ⟨(keep .x9 (by decide)).trans cur.peer,(keep .x21 (by decide)).trans cur.now,
     (keep .x24 (by decide)).trans cur.output,(keep .x25 (by decide)).trans cur.state⟩,written.here e⟩
  unfold saveTotalEvents
  rw [← ev];exact edge (.done _ _)

def restoreTotalEvents (c : Call) :=
  [event c.base 130 (some (c.frame + word 120,8)),event c.base 131 (some (c.frame+112,8))]

theorem restoreTotal (e : Boundary c p s) (l : Live c p s t 130) (fr : Frame c p s t)
    (f : File) (cur : Context c t) {x : Word} (answer : slotValue c p t 120 = count c.a.q)
    (total : slotValue c p t 112 = x) :
    ∃ u, Segment c.base c.caller t f (restoreTotalEvents c) u (setD f 0 x) ∧
      Live c p s u 132 ∧ Frame c p s u ∧ Context c u ∧ u.regs.get? .x10 = some (count c.a.q) := by
  obtain ⟨a,r1,l1,k1,y⟩ := l.slotLoad (b:=131) e f fr.sp (.Regidx 10) .x10 (fun v => v)
    120 120 (by decide) (by decide) rfl rfl IdxFind.RISCV64.put10 rfl (by decide) (by decide) rfl
  have ptr := (k1.gpr .x2 (by decide) (by decide)).trans fr.sp
  have arg := slotOperand e 112 (by decide) (by decide) ((slotMem k1.mem c p 112).trans total)
  have ev : observe c.base (siteAt 131) a = event c.base 131 (some (c.frame+112,8)) := by
    change (⟨_,_,(a.regs.get? .x2).map fun v => (v + 112,8)⟩ : Observation) = _
    rw [ptr];rfl
  obtain ⟨u,r2,l2,k2⟩ := l1.fld (j:=132) e f (.Regidx 2) 112 .total rfl
    arg.allowed arg.aligned (ptr:=c.frame) rfl
    (ConnHandle.RISCV64.read_x2 _ _ ((prepare_read (by decide)).trans ptr)) arg.value ev rfl
  have keep := k1.later k2
  exact ⟨u,r1.append r2,l2,fr.change keep (by decide),cur.change keep (by decide),
    (k2.gpr .x10 (by decide)).trans (y.trans (congrArg some answer))⟩

def globalEvents (c : Call) (total : Word) :=
  (capEvents c total ++ appTermsEvents c c.a.peer c.a.state) ++
    saveTotalEvents c ++ ipPath c ++ restoreTotalEvents c ++ ipEvents c ++ penaltyBranchEvents c

theorem globalTerms (e : Boundary c p s) (lib : Linked c p s) (l : Live c p s t 109)
    (fr : Frame c p s t) (f : File) (cur : Context c t) :
    ∃ u g, Path c t f (globalEvents c (f 0)) u g ∧ Live c p s u 149 ∧ Frame c p s u ∧
      u.regs.get? .x24 = some c.a.output ∧
      g 0 = penalty .riscv64 c.a.q (colocation .riscv64 c.a.q (application .riscv64 c.a.q (f 0))) := by
  obtain ⟨a,y,r1,l1,k1,app⟩ := applyApplication e l fr.same f cur.peer cur.state
  obtain ⟨b,r2,l2,fr2,c2,slot⟩ := saveTotal e l1 (fr.temps k1.temps) y (cur.temps k1.temps)
  obtain ⟨d,r3,l3,fr3,c3,ans,old⟩ := callIpCount e lib l2 fr2 y c2 slot
  obtain ⟨v,r4,l4,fr4,c4,ip⟩ := restoreTotal e l3 fr3 y c3 ans old
  obtain ⟨w,z,r5,l5,k5,excessVal⟩ := applyIP e l4 fr4.same (setD y 0 (y 0)) c4.state ip
  have fr5 := fr4.mem k5.mem (k5.gpr .x2 (by decide) (by decide))
  obtain ⟨u,g,r6,l6,k6,result⟩ := applyPenalty e l5 fr5.same z
    ((k5.gpr .x9 (by decide) (by decide)).trans c4.peer)
    ((k5.gpr .x25 (by decide) (by decide)).trans c4.state)
  have path := (((((Path.localSteps r1).append (.localSteps r2)).append r3).append
    (.localSteps r4)).append (.localSteps r5)).append (.localSteps r6)
  refine ⟨u,g,path,l6,fr5.change k6 (by decide),
    (k6.gpr .x24 (by decide) (by decide)).trans ((k5.gpr .x24 (by decide) (by decide)).trans c4.output),?_⟩
  rw [result,excessVal,setEq,app]

def computeEvents (c : Call) :=
  beginEvents c ++ if c.a.q.scoring = 0 then [] else allTopicEvents c ++
    globalEvents c (topics .riscv64 c.a.q 0 0 c.a.q.topicCount)

theorem compute (e : Boundary c p s) (lib : Linked c p s) (f : File) :
    ∃ u g, Path c s f (computeEvents c) u g ∧ Live c p s u 149 ∧ Frame c p s u ∧
      u.regs.get? .x24 = some c.a.output ∧ g 0 = (reference .riscv64 c.a.q).2 := by
  obtain ⟨a,r1,l1,fr1,c1,peer⟩ := beginScore e f
  unfold computeEvents
  by_cases off : c.a.q.scoring = 0
  · rw [if_pos off] at l1 ⊢
    rw [List.append_nil]
    refine ⟨a,setD f 0 0,.localSteps r1,l1,fr1,c1.output,?_⟩
    simp only [reference,if_pos off,setEq]
  · rw [if_neg off] at l1 ⊢
    obtain ⟨b,y,r2,l2,fr2,c2,subt⟩ := allTopics e lib l1 fr1 (setD f 0 0) c1 peer
    obtain ⟨u,g,r3,l3,fr3,output,result⟩ := globalTerms e lib l2 fr2 y c2
    simp only [setEq] at subt
    rw [subt] at r3 result
    exact ⟨u,g,(Path.localSteps r1).append (r2.append r3),l3,fr3,output,
      by simp only [reference,if_neg off,result]⟩

end Libp2p.PeerScore.RISCV64
