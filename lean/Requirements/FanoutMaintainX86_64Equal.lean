import Requirements.FanoutMaintainX86_64Execution

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def localEvents (c : Call) :=
  leadEvents c ++ (if expired c.a.q then staleEvents c else intakeEvents c) ++
    rebuildEvents c ++ (if (retained c.a.q).length < goal c.a.q then
    chooseEvents c ++ setupEvents c ++ drawEvents c ++ walkEvents c (limit c.a.q) ++ stopEvents c
    else []) ++ restoreEvents c

def picks (c : Call) (d : Checkpoints) :=
  let q := plan c d.draw
  Shuffle.choices (q.key (byteView d.draw.mem)) (q.counter (byteView d.draw.mem)) q.count

def Bounded (c : Call) (d : Checkpoints) :=
  (localEvents c).length ≤ 104 + 30*c.a.q.count ∧
  (¬expired c.a.q → (Candidates.X86_64.events c.candidates d.first (intake c.a.q)).length ≤ 10 + 96*c.a.q.count) ∧
  ((retained c.a.q).length < goal c.a.q →
    (Candidates.X86_64.events c.candidates d.collect (initial c.a.q)).length ≤ 10 + 96*c.a.q.count ∧
    (picks c d).length ≤ c.a.q.count)

def SameTrace (c b : Call) (d f : Checkpoints) :=
  localEvents c = localEvents b ∧
  (¬expired c.a.q → (Candidates.X86_64.events c.candidates d.first (intake c.a.q)) =
    (Candidates.X86_64.events b.candidates f.first (intake b.a.q))) ∧
  ((retained c.a.q).length < goal c.a.q →
    (Candidates.X86_64.events c.candidates d.collect (initial c.a.q)) =
      (Candidates.X86_64.events b.candidates f.collect (initial b.a.q)) ∧
    picks c d = picks b f ∧
    Shuffle.SamePlacement (plan c d.draw) (plan b f.draw) ∧
    ∀ j k n, Shuffle.X86_64.touches ((plan c d.draw).plan j k) n =
      Shuffle.X86_64.touches ((plan b f.draw).plan j k) n)

def PublicTraceClaim : Prop :=
  Shuffle.X86_64.PublicTraceClaim ∧
  ∀ rights c a s t, SamePublic c.a a → Boundary rights c s → Boundary rights ({c with a := a}) t →
    ∃ d f u v, Execution rights c s d u ∧ Execution rights {c with a := a} t f v ∧
      SameTrace c {c with a := a} d f

def Results (post : Call → Cpu → Checkpoints → Cpu → Prop) :=
  ∀ rights c s, Boundary rights c s → ∃ d u, Execution rights c s d u ∧ post c s d u

def ReferenceClaim : Prop := Results (fun c _ _ u => Value c u)
def ABIClaim : Prop := Results (fun _ s _ u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal Candidates.X86_64.requirements ∧ Discv5.Baseline.Equal Shuffle.X86_64.requirements ∧
  Results (fun c s d u => Same c s u.mem ∧ Nested c d)
def TerminationClaim : Prop :=
  Shuffle.X86_64.TerminationClaim ∧
  ∀ rights c s, Boundary rights c s → ∃ d u, Execution rights c s d u ∧ Bounded c d ∧
    ∀ f v, Execution rights c s f v → v = u
def DisclosureClaim : Prop := Results (fun c s _ u => Value c u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results (fun c s d u => Good c s d u)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .lea .q _ _ | .bin .test .q _ _ | .bin .or .q _ _ | .bin .xor .d _ _
  | .shift .shl .q _ (.imm8 _) | .shift .shr .q _ (.imm8 _) | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
  | .mov .d _ _ | .imulr .q _ _ _ | .jcc .ae _ | .bin .cmp .q _ _
  | .call (.rel _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    Candidates.X86_64.requirements.timing ∧ Shuffle.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.FanoutMaintain.X86_64
