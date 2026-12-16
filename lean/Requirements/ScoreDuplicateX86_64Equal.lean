import Models.ScoreDuplicateX86_64Contract

namespace Libp2p.ScoreDuplicate.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .call (.rel _) | .imulr .q _ (.reg _ _) (some 456) | .shift .shl .q _ (.imm8 _)
  | .mov .w (.mem _) (.reg _ _) | .jcc .b _ => true
  | _ => HeapAlloc.X86_64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | deliver (es : List Observation)
  | invalid (es : List Observation × List BehaviourPenalty.X86_64.Event)

noncomputable def report (b : Word) (s : Cpu) (q : Request) (u : Cpu) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .deliver => .deliver (ScoreDelivery.X86_64.events (b-240) u (delivery q))
  | .invalid => .invalid (ScoreInvalid.X86_64.events (b+15184) u (reject q))

def Record.cost : Record → Nat
  | .code es => es.length
  | .deliver es => es.length
  | .invalid es => es.1.length + es.2.length

def Observed (r : Rights) (b : Word) (s : Cpu) (q : Request) (t v : Cpu) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece r b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed r b s q u v ks rest

structure Public (s t : Cpu) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.regs.rsp = t.regs.rsp
  status : q.status = z.status
  duplicate : member q = member z
  length : q.entries.length = z.entries.length
  timely : q.now - q.validated ≤ q.window ↔ z.now - z.validated ≤ z.window
  seen : q.seen = z.seen
  start : q.start = z.start
  topic : q.topic = z.topic
  positive : accept q → delivery q = delivery z
  negative : penalize q → reject q = reject z

def PublicTraceClaim : Prop := ∀ r b s t q z, Boundary r b s q → Boundary r b t z → Public s t q z →
  ∃ x y records, Run r b s x q ∧ Run r b t y z ∧
    Observed r b s q s x (route q) records ∧ Observed r b t z t y (route z) records

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => Agrees s t q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal ScoreDelivery.X86_64.requirements ∧
    Discv5.Baseline.Equal ScoreInvalid.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q =>
    (∀ u, Run r b s u q → u = t) ∧
    ∃ records, Observed r b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 90)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _r _b s t q => ABI s t ∧ Agrees s t q)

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
    ScoreDelivery.X86_64.requirements.timing ∧ ScoreInvalid.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreDuplicate.X86_64
