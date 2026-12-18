import Models.OnPartialSendARM64Contract

namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.Offset .sp _) | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.PostIndex .sp _) | .bl _
  | .logicalImm .W64 .AND _ _ _ | .moveWide .W64 .MOVN _ _ _
  | .dataProc3 .W64 .MADD _ _ _ _ | .addSubImm .W64 .SUBS .xzr _ 1 false => true
  | i => HeapAlloc.ARM64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | find (es : List TopicFind.ARM64.Observation)
  | transmit (es : List Observation)

noncomputable def report (b : Word) (s : State) (q : Request) (u : State) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .find => .find (TopicFind.ARM64.events (b-22512) u q.key)
  | .transmit f => .transmit (GSSendPartial.ARM64.events (b+27184) u (packet q f))

def Record.cost : Record → Nat
  | .code es => es.length
  | .find es => es.length
  | .transmit es => es.length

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
  enable : q.enabled = 0 ↔ z.enabled = 0
  capability : negotiated q ↔ negotiated z
  nonempty : msg q = 0 ↔ msg z = 0
  requests : wants q ↔ wants z
  optional : metaLen q = 0 ↔ metaLen z = 0
  slot : topicAddr (ptr s) q = topicAddr (ptr t) z
  payload : out s = out t
  request : ∀ f, selection q = some f → packet q f = packet z f

def PublicTraceClaim : Prop := ∀ b s t q z, CallBoundary b s q → CallBoundary b t z → Public s t q z →
  ∃ x y records, Run b s x q ∧ Run b t y z ∧
    Observed b s q s x (route q) records ∧ Observed b t z t y (route z) records

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ Matches b s q t)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal TopicFind.ARM64.requirements ∧
    Discv5.Baseline.Equal GSSendPartial.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q =>
    (∀ u, Run b s u q → u = t) ∧
    ∃ records, Observed b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 9064 + (10 * q.key.count + 14) * q.key.entries.length + 16 +
        8 * ((GSSendPartial.payload (packet q true)).length + (GSSendPartial.payload (packet q false)).length))
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ ptr t = 0 ∧ Matches b s q t)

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
    GSSendPartial.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnPartialSend.ARM64
