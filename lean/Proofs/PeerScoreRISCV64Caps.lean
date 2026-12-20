import Proofs.PeerScoreRISCV64CapMin
import Proofs.PeerScoreRISCV64TimeMin
import Proofs.PeerScoreRISCV64CapLoads
import Proofs.PeerScoreRISCV64Rounded
import Proofs.PeerScoreRISCV64Fields
import Proofs.PeerScoreRISCV64TimeOps
import Proofs.PeerScoreRISCV64AppOps
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


theorem convert67 (e : Boundary c p s) (l : Live c p s t 67) (f : File) {x : Word}
    (read : t.regs.get? .x28 = some x) :
    Step c p s t f 67 68 none (setD f 10 (PeerScore.Binary64.convert x)) := by
  have step := l.convert (j:=68) e f .left (.Regidx 28) x rfl
    (IdxFind.RISCV64.reg28 _ _ ((prepare_read (by decide)).trans read)) rfl rfl
  exact (congrArg (fun fn : Word → Word => Step c p s t f 67 68 none (setD f 10 (fn x)))
    convertedValue).mp step

def timePath (c : Call) (i : Nat) (x : Word) :=
  [event c.base 67,event c.base 68 (some (c.a.params i + 24,8))] ++
  min69Events c x (c.a.q.topic i).timeCap ++
  timeTermsEvents c (c.a.params i)

def timeEvents (c : Call) (i : Nat) :=
  timePath c i (PeerScore.Binary64.convert (quanta c.a.q (c.a.q.topic i)))

theorem applyTimeWith (e : Boundary c p s) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (x : Word) (cv : Step c p s t f 67 68 none (setD f 10 x)) (zero : f 1 = 0) :
    ∃ u g, Segment c.base c.caller t f (timePath c i x) u g ∧ Live c p s u 80 ∧
      Scratch t u ∧ g 0 = f 0 ∧ g 1 = PeerScore.Binary64.weighted .riscv64 0
        (PeerScore.Binary64.minimum .riscv64 x (c.a.q.topic i).timeCap) (c.a.q.topic i).timeWeight := by
  have data := e.inputs.topic i hi
  let g := setD f 10 x
  obtain ⟨a,r1,l1,k1⟩ := cv
  obtain ⟨b,r2,l2,k2⟩ := fld68 e l1 g ((k1.gpr .x22 (by decide)).trans r22)
    ((h.params e hi 24 (by decide) (by decide) data.timeCap).later k1)
  let y := setD g 11 (c.a.q.topic i).timeCap
  obtain ⟨m,z,r3,l3,k3,z0,z1,z10⟩ := min69 e l2 y
  have keep := (k1.trans k2).scratch.trans k3
  obtain ⟨u,out,r4,l4,k4,total,subt⟩ := timeTerms e l3 z
    ((keep.gpr .x22 (by decide) (by decide)).trans r22)
    ((h.later keep.mem).params e hi 8 (by decide) (by decide) data.timeWeight)
  refine ⟨u,out,((r1.append r2).append r3).append r4,l4,keep.trans k4.scratch,total.trans z0,?_⟩
  have init : z 1 = 0 := z1.trans zero
  have capped : z 10 = PeerScore.Binary64.minimum .riscv64 x (c.a.q.topic i).timeCap := z10
  simp only [subt,init,capped]
  rfl

theorem applyTime (e : Boundary c p s) (l : Live c p s t 67) (h : Same c p s t)
    (f : File) {i : Nat} (hi : i < c.a.q.topicCount)
    (r22 : t.regs.get? .x22 = some (c.a.params i))
    (r28 : t.regs.get? .x28 = some (quanta c.a.q (c.a.q.topic i))) (zero : f 1 = 0) :
    ∃ u g, Segment c.base c.caller t f (timeEvents c i) u g ∧ Live c p s u 80 ∧
      Scratch t u ∧ g 0 = f 0 ∧ g 1 = timeInMesh .riscv64 c.a.q (c.a.q.topic i) :=
  applyTimeWith e h f hi r22 _ (convert67 e l f r28) zero

def capEvents (c : Call) (x : Word) :=
  [event c.base 109 (some (c.a.state + 1040,8)),event c.base 110,event c.base 111,event c.base 112] ++
  if PeerScore.Binary64.less .riscv64 0 c.a.q.cap then min113Events c x c.a.q.cap else []

theorem applyCap (e : Boundary c p s) (l : Live c p s t 109) (h : Same c p s t)
    (f : File) (r25 : t.regs.get? .x25 = some c.a.state) :
    ∃ u g, Segment c.base c.caller t f (capEvents c (f 0)) u g ∧ Live c p s u 121 ∧
      Scratch t u ∧ g 0 = (if PeerScore.Binary64.less .riscv64 0 c.a.q.cap
        then PeerScore.Binary64.minimum .riscv64 (f 0) c.a.q.cap else f 0) := by
  obtain ⟨a,r1,l1,k1⟩ := fld109 e l f r25 (h.header e 1040 (by decide) (by decide) e.inputs.cap)
  let g := setD f 11 c.a.q.cap
  obtain ⟨b,r2,l2,k2⟩ := l1.move (j:=111) e g .zero (.Regidx 0) 0 rfl rfl rfl rfl
  let y := setD g 12 0
  obtain ⟨d,r3,l3,k3⟩ := less111 e l2 y
  have keep := ((k1.trans k2).thenChange k3).scratch (by decide)
  have path := (r1.append r2).append r3
  change Live c p s d (if PeerScore.Binary64.less .riscv64 0 c.a.q.cap then 113 else 121) at l3
  cases ok : PeerScore.Binary64.less .riscv64 0 c.a.q.cap
  · simp only [ok,Bool.false_eq_true,if_false] at l3
    refine ⟨d,y,?_,l3,keep,rfl⟩
    simp only [capEvents,ok,Bool.false_eq_true,if_false,List.append_nil]
    exact path
  · simp only [ok,if_true] at l3
    obtain ⟨u,z,r4,l4,k4,z0⟩ := min113 e l3 y
    refine ⟨u,z,?_,l4,keep.trans k4,z0⟩
    simp only [capEvents,ok,if_true]
    exact path.append r4

theorem applyApplication (e : Boundary c p s) (l : Live c p s t 109) (h : Same c p s t)
    (f : File) (r9 : t.regs.get? .x9 = some c.a.peer) (r25 : t.regs.get? .x25 = some c.a.state) :
    ∃ u g, Segment c.base c.caller t f (capEvents c (f 0) ++ appTermsEvents c c.a.peer c.a.state) u g ∧
      Live c p s u 125 ∧ Scratch t u ∧ g 0 = application .riscv64 c.a.q (f 0) := by
  obtain ⟨a,y,r1,l1,k1,capped⟩ := applyCap e l h f r25
  have h1 := h.later k1.mem
  obtain ⟨u,z,r2,l2,k2,total⟩ := appTerms e l1 y
    ((k1.gpr .x9 (by decide) (by decide)).trans r9) ((k1.gpr .x25 (by decide) (by decide)).trans r25)
    (h1.peer e 120 (by decide) (by decide) e.inputs.app)
    (h1.header e 992 (by decide) (by decide) e.inputs.appWeight)
  refine ⟨u,z,r1.append r2,l2,k1.trans k2.scratch,?_⟩
  simp only [total,capped]
  rfl

end Libp2p.PeerScore.RISCV64
