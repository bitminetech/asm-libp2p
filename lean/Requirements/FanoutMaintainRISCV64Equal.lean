import Requirements.FanoutMaintainRISCV64Execution
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def localEvents (c : Call) :=
  leadEvents c ++ (if expired c.a.q then staleEvents c else intakeEvents c) ++
    rebuildEvents c ++ (if (retained c.a.q).length < goal c.a.q then
    chooseEvents c ++ setupEvents c ++ drawEvents c ++ walkEvents c (limit c.a.q) ++ stopEvents c
    else []) ++ restoreEvents c

def picks (c : Call) (d : Checkpoints) :=
  let q := plan c d.draw
  Shuffle.choices (q.key (c.cpu d.draw).mem) (q.counter (c.cpu d.draw).mem) q.count

def Bounded (c : Call) (d : Checkpoints) :=
  (localEvents c).length ≤ 104 + 30*c.a.q.count ∧
  (¬expired c.a.q → (Candidates.RISCV64.events (c.scan (c.base+112) (intake c.a.q))).length ≤ 10 + 96*c.a.q.count) ∧
  ((retained c.a.q).length < goal c.a.q →
    (Candidates.RISCV64.events (c.scan (c.base+268) (initial c.a.q))).length ≤ 10 + 96*c.a.q.count ∧
    (picks c d).length ≤ c.a.q.count)

def SameTrace (c b : Call) (d f : Checkpoints) :=
  localEvents c = localEvents b ∧
  (¬expired c.a.q → (Candidates.RISCV64.events (c.scan (c.base+112) (intake c.a.q))) =
    (Candidates.RISCV64.events (b.scan (b.base+112) (intake b.a.q)))) ∧
  ((retained c.a.q).length < goal c.a.q →
    (Candidates.RISCV64.events (c.scan (c.base+268) (initial c.a.q))) =
      (Candidates.RISCV64.events (b.scan (b.base+268) (initial b.a.q))) ∧
    picks c d = picks b f ∧
    Shuffle.SamePlacement (plan c d.draw) (plan b f.draw) ∧
    ∀ j k n, Shuffle.RISCV64.touches ((plan c d.draw).plan j k) n =
      Shuffle.RISCV64.touches ((plan b f.draw).plan j k) n)

def PublicTraceClaim : Prop :=
  Shuffle.RISCV64.PublicTraceClaim ∧
  ∀ p c a s t, SamePublic c.a a → Boundary c p s → Boundary ({c with a := a}) p t →
    ∃ d f u v, Execution p c s d u ∧ Execution p {c with a := a} t f v ∧
      SameTrace c {c with a := a} d f

def Results (post : Mapping → Call → Machine → Checkpoints → Machine → Prop) :=
  ∀ p c s, Boundary c p s → ∃ d u, Execution p c s d u ∧ post p c s d u

def ReferenceClaim : Prop := Results (fun p c _ _ u => Value p c u)
def ABIClaim : Prop := Results (fun p c s _ u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal Candidates.RISCV64.requirements ∧ Discv5.Baseline.Equal Shuffle.RISCV64.requirements ∧
  Results (fun p c s d u => Same c p s u ∧ Nested c d)
def TerminationClaim : Prop :=
  Shuffle.RISCV64.TerminationClaim ∧
  ∀ p c s, Boundary c p s → ∃ d u, Execution p c s d u ∧ Bounded c d ∧
    ∀ f v, Execution p c s f v → v = u
def DisclosureClaim : Prop := Results (fun p c s _ u => Value p c u ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results (fun p c s d u => Good p c s d u)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
  | .MUL (_,_,_,⟨.Low,.Signed,.Signed⟩) | .LOAD (_,_,_,true,4)
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    Candidates.RISCV64.requirements.timing ∧ Shuffle.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.FanoutMaintain.RISCV64
