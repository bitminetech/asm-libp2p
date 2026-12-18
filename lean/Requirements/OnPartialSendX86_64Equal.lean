import Models.OnPartialSendX86_64Contract

namespace Libp2p.OnPartialSend.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .call (.rel _) | .bin .and .q _ _ | .imulr .q _ _ _ | .shift .shl .q _ (.imm8 32) => true
  | _ => HeapAlloc.X86_64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | find (es : List Observation)
  | transmit (es : List Observation)

noncomputable def report (b : Word) (s : Cpu) (q : Request) (u : Cpu) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .find => .find (TopicFind.X86_64.events (b-23872) u q.key)
  | .transmit f => .transmit (GSSendPartial.X86_64.events (b+29520) u (packet q f))

def Record.cost : Record → Nat
  | .code es => es.length
  | .find es => es.length
  | .transmit es => es.length

def Observed (r : Rights) (b : Word) (s : Cpu) (q : Request) (t v : Cpu) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece r b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed r b s q u v ks rest

structure Public (s t : Cpu) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.regs.rsp = t.regs.rsp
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

def PublicTraceClaim : Prop := ∀ r b s t q z, Boundary r b s q → Boundary r b t z → Public s t q z →
  ∃ x y records, Run r b s x q ∧ Run r b t y z ∧
    Observed r b s q s x (route q) records ∧ Observed r b t z t y (route z) records

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ Matches b s q t)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal TopicFind.X86_64.requirements ∧
    Discv5.Baseline.Equal GSSendPartial.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q =>
    (∀ u, Run r b s u q → u = t) ∧
    ∃ records, Observed r b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 9064 + (8 * q.key.count + 13) * q.key.entries.length + 15 +
        8 * ((GSSendPartial.payload (packet q true)).length + (GSSendPartial.payload (packet q false)).length))
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ t.regs.rax = 0 ∧ Matches b s q t)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ TopicFind.X86_64.requirements.timing ∧
    GSSendPartial.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnPartialSend.X86_64
