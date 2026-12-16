import Models.YamuxStreamX86_64Contract

namespace Libp2p.YamuxStream.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

def timingSafe := StreamNew.X86_64.timingSafe

inductive Record where
  | code (es : List Observation)
  | find (es : List Observation)
  | create (es : List Observation) (nested : List Observation)
  | reset (es : List MuxRst.X86_64.Event)

noncomputable def report (b : Word) (s : Cpu) (q : Request) (u : Cpu) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .find side => .find (MuxFind.X86_64.events (b-976) u (query q side))
  | .create => .create ((StreamNew.X86_64.stages q.stream).map (StreamNew.X86_64.event (b-8208) u q.stream))
      (StreamNew.X86_64.lookupTrace (b-8208) u q.stream)
  | .reset => .reset (MuxRst.X86_64.callTrace (b-896) u q.resets)

def Record.cost : Record → Nat
  | .code es => es.length
  | .find es => es.length
  | .create es nested => es.length + nested.length
  | .reset es => es.length

def Observed (r : Rights) (b : Word) (s : Cpu) (q : Request) (t v : Cpu) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece r b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed r b s q u v ks rest

structure Public (s t : Cpu) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  output : out s = out t
  stack : s.regs.rsp = t.regs.rsp
  side : q.side = z.side
  result : lookup q q.side = lookup z z.side
  parity : peerID q = peerID z
  full : 256 ≤ q.backlog.toNat ↔ 256 ≤ z.backlog.toNat
  reset : q.resets = z.resets
  find : ∀ side, MuxFind.SameLayout (query q side) (query z side)
  layout : AllocSlot.SameLayout q.stream.table z.stream.table
  slot : StreamNew.slot q.stream = StreamNew.slot z.stream
  owner : conn q = conn z
  head : q.stream.head = z.stream.head

def PublicTraceClaim : Prop := ∀ r b s t q z, Boundary r b s q → Boundary r b t z → Public s t q z →
  ∃ x y records, Run r b s x q ∧ Run r b t y z ∧
    Observed r b s q s x (route q) records ∧ Observed r b t z t y (route z) records

def Matches (s t : Cpu) (q : Request) :=
  ∀ y, ¬scratch s y → t.mem.read y =
    (reference write (fun m p x => m.writeSize .d p (x.setWidth 64)) (ptr s) (out s) q s.mem).read y

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ Matches s t q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal MuxFind.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamNew.X86_64.requirements ∧
    Discv5.Baseline.Equal MuxRst.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q =>
    (∀ u, Run r b s u q → u = t) ∧
    ∃ records, Observed r b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 1450 + 26*q.chain.length + 11*q.stream.table.heads.length)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _r _b s t q => Preserved s t ∧ Matches s t q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ MuxFind.X86_64.requirements.timing ∧
    StreamNew.X86_64.requirements.timing ∧ MuxRst.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.YamuxStream.X86_64
