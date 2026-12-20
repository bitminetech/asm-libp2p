import Proofs.PeerScoreRISCV64Integer
import Proofs.PeerScoreRISCV64Caps
import Proofs.PeerScoreRISCV64ColocationOps
import Proofs.PeerScoreRISCV64Penalty
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


structure GlobalFrame (t u : Machine) : Prop where
  mem : u.mem = t.mem
  gpr : ∀ r, integer r → r ∉ [Register.x5,.x10] → u.regs.get? r = t.regs.get? r

theorem globalFrame {v : Machine} (a : Changed t u .x5) (b : Changed u v .x10) :
    GlobalFrame t v := by
  refine ⟨b.mem.trans a.mem,?_⟩
  intro r g n
  simp at n
  exact (b.gpr r g n.2).trans (a.gpr r g n.1)

theorem convert135 (e : Boundary c p s) (l : Live c p s t 135) (f : File) {x : Word}
    (read : t.regs.get? .x10 = some x) :
    Step c p s t f 135 136 none (setD f 10 (PeerScore.Binary64.convert x)) := by
  have step := l.convert (j:=136) e f .left (.Regidx 10) x rfl
    (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans read)) rfl rfl
  exact (congrArg (fun fn : Word → Word => Step c p s t f 135 136 none (setD f 10 (fn x)))
    convertedValue).mp step

def excessEvents (c : Call) :=
  [event c.base 134,event c.base 135] ++ ipTermsEvents c c.a.state

private theorem weightExcess (e : Boundary c p s) (h : Same c p s t) (f : File)
    (r25 : t.regs.get? .x25 = some c.a.state) (x : Word)
    (step : Step c p s t f 135 136 none (setD f 10 x)) :
    ∃ u g, Segment c.base c.caller t f ([event c.base 135] ++ ipTermsEvents c c.a.state) u g ∧
      Live c p s u 140 ∧ Preserves t u ∧
      g 0 = PeerScore.Binary64.weighted .riscv64 (f 0)
        (PeerScore.Binary64.square .riscv64 x) c.a.q.ipWeight := by
  obtain ⟨b,r2,l2,k2⟩ := step
  obtain ⟨u,g,r3,l3,k3,total⟩ := ipTerms e l2 (setD f 10 x)
    ((k2.gpr .x25 (by decide)).trans r25)
    ((h.later k2.mem).header e 1000 (by decide) (by decide) e.inputs.ipWeight)
  exact ⟨u,g,r2.append r3,l3,k2.trans k3,total⟩

theorem excess (e : Boundary c p s) (l : Live c p s t 134) (h : Same c p s t)
    (f : File) (r25 : t.regs.get? .x25 = some c.a.state)
    (r5 : t.regs.get? .x5 = some c.a.q.ipThreshold)
    (r10 : t.regs.get? .x10 = some (count c.a.q))
    (above : c.a.q.ipThreshold < count c.a.q) :
    ∃ u g, Segment c.base c.caller t f (excessEvents c) u g ∧ Live c p s u 140 ∧
      Changed t u .x10 ∧ g 0 = colocation .riscv64 c.a.q (f 0) := by
  obtain ⟨a,r1,l1,k1,diff⟩ := l.assign (j:=135) e f .x10 (count c.a.q - c.a.q.ipThreshold) rfl
    (by decide) (by decide) rfl rfl (fun z => integer_run z _
      (Observed.RISCV64.execute_sub _ _ (.Regidx 5) (.Regidx 10) (.Regidx 10) (count c.a.q) c.a.q.ipThreshold
        (IdxFind.RISCV64.reg10 _ _ ((prepare_read (by decide)).trans r10))
        (IdxFind.RISCV64.reg5 _ _ ((prepare_read (by decide)).trans r5)) (IdxFind.RISCV64.put10 _ _)))
  obtain ⟨u,g,r2,l2,k2,total⟩ := weightExcess e (h.later k1.mem) f
    ((k1.gpr .x25 (by decide) (by decide)).trans r25) _ (convert135 e l1 f diff)
  refine ⟨u,g,r1.append r2,l2,k1.later k2,?_⟩
  rw [colocation,if_pos above]
  exact total

def ipEvents (c : Call) :=
  [event c.base 132 (some (c.a.state + 1008,8)),event c.base 133] ++
    if c.a.q.ipThreshold < count c.a.q then excessEvents c else []

theorem applyIP (e : Boundary c p s) (l : Live c p s t 132) (h : Same c p s t)
    (f : File) (r25 : t.regs.get? .x25 = some c.a.state)
    (r10 : t.regs.get? .x10 = some (count c.a.q)) :
    ∃ u g, Segment c.base c.caller t f (ipEvents c) u g ∧ Live c p s u 140 ∧
      GlobalFrame t u ∧ g 0 = colocation .riscv64 c.a.q (f 0) := by
  obtain ⟨a,r1,l1,k1,th⟩ := ld132 e l f r25
    (h.header e 1008 (by decide) (by decide) e.inputs.ipThreshold)
  obtain ⟨b,r2,l2,k2⟩ := ge133 e l1 f th ((k1.gpr .x10 (by decide) (by decide)).trans r10)
  have keep := k1.later k2
  unfold ipEvents
  by_cases above : c.a.q.ipThreshold < count c.a.q
  · rw [if_pos above] at l2 ⊢
    obtain ⟨u,g,r3,l3,k3,total⟩ := excess e l2 (h.later keep.mem) f
      ((keep.gpr .x25 (by decide) (by decide)).trans r25) ((k2.gpr .x5 (by decide)).trans th)
      ((keep.gpr .x10 (by decide) (by decide)).trans r10) above
    exact ⟨u,g,(r1.append r2).append r3,l3,globalFrame keep k3,total⟩
  · rw [if_neg above] at l2 ⊢
    refine ⟨b,f,r1.append r2,l2,globalFrame keep ⟨rfl,fun _ _ _ => rfl⟩,?_⟩
    rw [colocation,if_neg above]

end Libp2p.PeerScore.RISCV64
