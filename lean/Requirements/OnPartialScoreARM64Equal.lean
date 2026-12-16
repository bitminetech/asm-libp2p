import Models.OnPartialScoreARM64Contract

namespace Libp2p.OnPartialScore.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.Offset .sp _) | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.PostIndex .sp _) | .bl _
  | .dataProc3 .W64 .MADD _ _ _ _ | .addSubImm .W64 .SUBS .xzr _ 1 false => true
  | i => HeapAlloc.ARM64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | find (es : List TopicFind.ARM64.Observation)
  | deliver (es : List Observation)
  | invalid (es : List Observation × List BehaviourPenalty.ARM64.Access)

noncomputable def report (b : Word) (s : State) (q : Request) (u : State) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .find => .find (TopicFind.ARM64.events (b-41072) u q.key)
  | .deliver => .deliver (ScoreDelivery.ARM64.events (b-12608) u (delivery q))
  | .invalid => .invalid (ScoreInvalid.ARM64.events (b+1952) u (reject q))

def Record.cost : Record → Nat
  | .code es => es.length
  | .find es => es.length
  | .deliver es => es.length
  | .invalid es => es.1.length + es.2.length

def Observed (b : Word) (s : State) (q : Request) (t v : State) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed b s q u v ks rest

structure Public (s t : State) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.sp = t.sp
  range : index q < q.peers.count ↔ index z < z.peers.count
  address : peerAddr (ptr s) q = peerAddr (ptr t) z
  status : connected q ↔ connected z
  lookup : TopicFind.SameLayout q.key z.key
  matchTopic : found q ↔ found z
  verdict : accept q ↔ accept z
  positive : connected q → found q → accept q → delivery q = delivery z
  negative : connected q → found q → ¬accept q → reject q = reject z

def PublicTraceClaim : Prop := ∀ b s t q z, CallBoundary b s q → CallBoundary b t z → Public s t q z →
  ∃ x y records, Run b s x q ∧ Run b t y z ∧
    Observed b s q s x (route q) records ∧ Observed b t z t y (route z) records

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => Agrees s t q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal TopicFind.ARM64.requirements ∧
    Discv5.Baseline.Equal ScoreDelivery.ARM64.requirements ∧
    Discv5.Baseline.Equal ScoreInvalid.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q =>
    (∀ u, Run b s u q → u = t) ∧
    ∃ records, Observed b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 90 + (10 * q.key.count + 14) * q.key.entries.length + 16)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _b s t q => ABI s t ∧ Agrees s t q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ TopicFind.ARM64.requirements.timing ∧
    ScoreDelivery.ARM64.requirements.timing ∧ ScoreInvalid.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnPartialScore.ARM64
