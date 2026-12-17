import Models.StreamFreeX86_64Contract

namespace Libp2p.StreamFree.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .cmov .e .q _ _ | .bin .test .q _ _ => true
  | _ => StreamReset.X86_64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | reset (es : List Observation)
  | free (es : List Observation)

def report (b : Word) (s : Cpu) (q : Request) (u : Cpu) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .reset => .reset (StreamReset.X86_64.events (b-73904) u q.reset)
  | .rpc => .free (HeapFree.X86_64.events (b-110304) u q.rpc)
  | .proposals => .free (HeapFree.X86_64.events (b-110304) u q.proposals)

def Record.cost : Record → Nat
  | .code es | .reset es | .free es => es.length

def Observed (r : Rights) (b : Word) (s : Cpu) (q : Request) (t v : Cpu) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece r b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed r b s q u v ks rest

structure Public (s t : Cpu) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.regs.rsp = t.regs.rsp
  queue : q.reset = z.reset
  rpc : q.rpc = z.rpc
  proposals : q.proposals = z.proposals
  connection : conn q = conn z
  previous : left q = left z
  successor : right q = right z
  peer : gossip q = gossip z

def PublicTraceClaim : Prop := ∀ r b s t q z, Boundary r b s q → Boundary r b t z → Public s t q z →
  ∃ x y records, Run r b s x q ∧ Run r b t y z ∧
    Observed r b s q s x (route q) records ∧ Observed r b t z t y (route z) records

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => Agrees b s t q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal HeapFree.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamReset.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q =>
    (∀ u, Run r b s u q → u = t) ∧
    ∃ records, Observed r b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 2000 + 942*q.reset.nodes.length)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ Agrees b s t q)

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
    HeapFree.X86_64.requirements.timing ∧ StreamReset.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamFree.X86_64
