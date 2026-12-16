import Models.YamuxStreamARM64Contract

namespace Libp2p.YamuxStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .cbz .W64 true _ _ | .logicalImm .W64 .AND _ _ 1
  | .addSubImm .W64 .SUBS .xzr _ 256 false => true
  | i => StreamNew.ARM64.timingSafe i

inductive Record where
  | code (es : List PeerRelease.ARM64.Observation)
  | find (es : List MuxFind.ARM64.Observation)
  | create (es : List PeerRelease.ARM64.Observation) (nested : List AllocSlot.ARM64.Observation)
  | reset (es : List MuxRst.ARM64.Access)

noncomputable def report (b : Word) (s : State) (q : Request) (u : State) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .find side => .find (MuxFind.ARM64.events (b-1008) u (query q side))
  | .create => .create ((StreamNew.ARM64.stages q.stream).map (StreamNew.ARM64.event (b-8048) u q.stream))
      (StreamNew.ARM64.lookupTrace (b-8048) u q.stream)
  | .reset => .reset (MuxRst.ARM64.callTrace (b-912) u q.resets)

def Record.cost : Record → Nat
  | .code es => es.length
  | .find es => es.length
  | .create es nested => es.length + nested.length
  | .reset es => es.length

def Observed (b : Word) (s : State) (q : Request) (t v : State) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed b s q u v ks rest

structure Public (s t : State) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  output : out s = out t
  stack : s.sp = t.sp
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

def PublicTraceClaim : Prop := ∀ b s t q z, CallBoundary b s q → CallBoundary b t z → Public s t q z →
  ∃ x y records, Run b s x q ∧ Run b t y z ∧
    Observed b s q s x (route q) records ∧ Observed b t z t y (route z) records

def Matches (s t : State) (q : Request) :=
  ∀ y, ¬scratch s y → t.mem.read8 y =
    (reference Memory.write64 Memory.write32 (ptr s) (out s) q s.mem).read8 y

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ Matches s t q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal MuxFind.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamNew.ARM64.requirements ∧
    Discv5.Baseline.Equal MuxRst.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q =>
    (∀ u, Run b s u q → u = t) ∧
    ∃ records, Observed b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 1450 + 26*q.chain.length + 11*q.stream.table.heads.length)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _b s t q => Preserved s t ∧ Matches s t q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ MuxFind.ARM64.requirements.timing ∧
    StreamNew.ARM64.requirements.timing ∧ MuxRst.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.YamuxStream.ARM64
