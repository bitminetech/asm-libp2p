import Requirements.FanoutMaintainARM64Execution

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def localEvents (c : Call) :=
  leadEvents c ++ (if expired c.a.q then staleEvents c else intakeEvents c) ++
    rebuildEvents c ++ (if (retained c.a.q).length < goal c.a.q then
    chooseEvents c ++ setupEvents c ++ drawEvents c ++ walkEvents c (limit c.a.q) ++ stopEvents c
    else []) ++ restoreEvents c

def picks (c : Call) (d : Checkpoints) :=
  let q := plan c d.draw
  Shuffle.choices (q.key d.draw.mem) (q.counter d.draw.mem) q.count

def Bounded (c : Call) (d : Checkpoints) :=
  (localEvents c).length ≤ 104 + 30*c.a.q.count ∧
  (¬expired c.a.q → (Candidates.ARM64.events c.candidates d.first (intake c.a.q)).length ≤ 10 + 96*c.a.q.count) ∧
  ((retained c.a.q).length < goal c.a.q →
    (Candidates.ARM64.events c.candidates d.collect (initial c.a.q)).length ≤ 10 + 96*c.a.q.count ∧
    (picks c d).length ≤ c.a.q.count)

def SameTrace (c b : Call) (d f : Checkpoints) :=
  localEvents c = localEvents b ∧
  (¬expired c.a.q → (Candidates.ARM64.events c.candidates d.first (intake c.a.q)) =
    (Candidates.ARM64.events b.candidates f.first (intake b.a.q))) ∧
  ((retained c.a.q).length < goal c.a.q →
    (Candidates.ARM64.events c.candidates d.collect (initial c.a.q)) =
      (Candidates.ARM64.events b.candidates f.collect (initial b.a.q)) ∧
    picks c d = picks b f ∧
    Shuffle.SamePlacement (plan c d.draw) (plan b f.draw) ∧
    ∀ j k n, Shuffle.ARM64.touches ((plan c d.draw).plan j k) n =
      Shuffle.ARM64.touches ((plan b f.draw).plan j k) n)

def PublicTraceClaim : Prop :=
  Shuffle.ARM64.PublicTraceClaim ∧
  ∀ c a s t, SamePublic c.a a → Boundary c s → Boundary ({c with a := a}) t →
    ∃ d f u v, Execution c s d u ∧ Execution {c with a := a} t f v ∧
      SameTrace c {c with a := a} d f

def Results (post : Call → State → Checkpoints → State → Prop) :=
  ∀ c s, Boundary c s → ∃ d u, Execution c s d u ∧ post c s d u

def ReferenceClaim : Prop := Results (fun c _ _ u => Value c u)
def ABIClaim : Prop := Results (fun _ s _ u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal Candidates.ARM64.requirements ∧ Discv5.Baseline.Equal Shuffle.ARM64.requirements ∧
  Results (fun c s d u => Same c s u.mem ∧ Nested c d)
def TerminationClaim : Prop :=
  Shuffle.ARM64.TerminationClaim ∧
  ∀ c s, Boundary c s → ∃ d u, Execution c s d u ∧ Bounded c d ∧
    ∀ f v, Execution c s f v → v = u
def DisclosureClaim : Prop := Results (fun c s _ u => Value c u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results (fun c s d u => Good c s d u)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .bitfield .W64 .UBFM _ _ _ _
  | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 _ _ _ | .b _
  | .ldr .W32 .W32 false _ _ | .logicalImm .W64 .ORR _ _ _ | .bCond .CS _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
  | .bl _ | .ret .lr => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    Candidates.ARM64.requirements.timing ∧ Shuffle.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.FanoutMaintain.ARM64
