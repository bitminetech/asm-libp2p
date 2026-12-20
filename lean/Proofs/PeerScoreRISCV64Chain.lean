import Proofs.PeerScoreRISCV64Points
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



variable {g h : File} {xs ys : List Observation}

def Point.effect (s : Machine) (f : File) (t : Machine) (g : File) : Point → Prop
  | .home i => (retireDecoded i.encoding.width i.instr f).run s = .ok (true,g) t
  | .index i => g = f ∧ (PeerIdx.RISCV64.retireDecoded i.encoding.width i.instr).run s = .ok true t
  | .parameters i => g = f ∧ (Params.RISCV64.retireDecoded i.encoding.width i.instr).run s = .ok true t
  | .pair i => g = f ∧ (PeerTopicAt.RISCV64.retireDecoded i.encoding.width i.instr).run s = .ok true t
  | .ip i => g = f ∧ (IpCount.RISCV64.retireDecoded i.encoding.width i.instr).run s = .ok true t

def Point.observation (c : Call) (s : Machine) : Point → Observation
  | .home i => observe c.base i s
  | .index i => indexObservation (PeerIdx.RISCV64.observe c.peerIndex i s)
  | .parameters i => parametersObservation (Params.RISCV64.observe c.params i s)
  | .pair i => pairObservation (PeerTopicAt.RISCV64.observe c.cell i s)
  | .ip i => ipObservation (IpCount.RISCV64.observe c.count i s)

theorem Point.deterministic {x : Point} (a : x.effect s f t g) (b : x.effect s f u h) :
    t = u ∧ g = h := by
  cases x <;> simp only [Point.effect] at a b
  · have e := EStateM.Result.ok.inj (a.symm.trans b)
    exact ⟨e.2,(Prod.mk.inj e.1).2⟩
  all_goals exact ⟨(EStateM.Result.ok.inj (a.2.symm.trans b.2)).2,a.1.trans b.1.symm⟩

inductive Chain (c : Call) : Machine → File → List Observation → Machine → File → Prop
  | done (s f) : Chain c s f [] s f
  | next {s t u f g h xs} (x : Point) (member : x ∈ points)
      (before : s.regs.get? .PC ≠ some c.caller)
      (pc : s.regs.get? .PC = some (c.base + x.offset)) (ran : x.effect s f t g)
      (rest : Chain c t g xs u h) :
      Chain c s f (x.observation c s :: xs) u h

theorem Chain.append (a : Chain c s f xs t g) (b : Chain c t g ys u h) :
    Chain c s f (xs ++ ys) u h := by
  induction a with
  | done => exact b
  | next pt mem pre pc ran _ ih => exact .next pt mem pre pc ran (ih b)

theorem Chain.unique (a : Chain c s f xs t g) (ra : t.regs.get? .PC = some c.caller)
    (b : Chain c s f ys u h) (rb : u.regs.get? .PC = some c.caller) :
    t = u ∧ g = h ∧ xs = ys := by
  induction a generalizing u h ys with
  | done =>
    cases b with
    | done => exact ⟨rfl,rfl,rfl⟩
    | next _ _ before => exact False.elim (before ra)
  | next x mem pre pc ran _ ih =>
    cases b with
    | done => exact False.elim (pre rb)
    | next y mem' _ pc' ran' rest =>
      obtain rfl := Point.unique mem mem' (pc.symm.trans pc')
      obtain ⟨rfl,rfl⟩ := Point.deterministic ran ran'
      obtain ⟨rfl,rfl,rfl⟩ := ih ra rest rb
      exact ⟨rfl,rfl,rfl⟩

end Libp2p.PeerScore.RISCV64
