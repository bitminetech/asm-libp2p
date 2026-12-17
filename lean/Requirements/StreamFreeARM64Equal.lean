import Models.StreamFreeARM64Contract

namespace Libp2p.StreamFree.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .condSelect .W64 .CSEL _ _ _ .EQ | .cbz .W64 false _ _
  | .addSubImm .W64 .SUB _ _ _ false | .addSubShift .W64 .SUBS _ _ _ .LSL 0 => true
  | i => StreamReset.ARM64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | reset (es : List Observation)
  | free (es : List Observation)

def report (b : Word) (s : State) (q : Request) (u : State) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .reset => .reset (StreamReset.ARM64.events (b-68208) u q.reset)
  | .rpc => .free (HeapFree.ARM64.events (b-103680) u q.rpc)
  | .proposals => .free (HeapFree.ARM64.events (b-103680) u q.proposals)

def Record.cost : Record → Nat
  | .code es | .reset es | .free es => es.length

def Observed (b : Word) (s : State) (q : Request) (t v : State) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed b s q u v ks rest

structure Public (s t : State) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.sp = t.sp
  queue : q.reset = z.reset
  rpc : q.rpc = z.rpc
  proposals : q.proposals = z.proposals
  connection : conn q = conn z
  previous : left q = left z
  successor : right q = right z
  peer : gossip q = gossip z

def PublicTraceClaim : Prop := ∀ b s t q z, CallBoundary b s q → CallBoundary b t z → Public s t q z →
  ∃ x y records, Run b s x q ∧ Run b t y z ∧
    Observed b s q s x (route q) records ∧ Observed b t z t y (route z) records

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => Agrees b s t q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal HeapFree.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamReset.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q =>
    (∀ u, Run b s u q → u = t) ∧
    ∃ records, Observed b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 2000 + 942*q.reset.nodes.length)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ Agrees b s t q)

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
    HeapFree.ARM64.requirements.timing ∧ StreamReset.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamFree.ARM64
