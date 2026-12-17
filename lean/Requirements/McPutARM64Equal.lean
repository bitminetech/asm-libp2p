import Models.McPutARM64Contract

namespace Libp2p.McPut.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.PreIndex .sp _) | .ldp .W64 false _ _ (.PostIndex .sp _)
  | .str .X64 _ (.Offset _ _)
  | .bl _ | .bCond .CC _ => true
  | i => IdxAdd.ARM64.timingSafe i

inductive Record where
  | code (es : List Observation)
  | remove (es : List Observation)
  | add (es : List IdxAdd.ARM64.Observation)

def report (b : Word) (s : State) (q : Request) (u : State) : Block → Record
  | .code path => .code (path.map (event b s q))
  | .reset => .code (clearedTrace b s q q.tx)
  | .remove => .remove (McDropTail.ARM64.events (b-96) u (dropRequest q))
  | .add => .add (IdxAdd.ARM64.events (b-1968) u (insert q) q.cells)

def Record.cost : Record → Nat
  | .code es | .remove es => es.length
  | .add es => es.length

def Observed (b : Word) (s : State) (q : Request) (t v : State) : List Block → List Record → Prop
  | [], records => t = v ∧ records = []
  | k::ks, records => ∃ u rest, Piece b s q t u k ∧ records = report b s q t k :: rest ∧
      Observed b s q u v ks rest

structure Public (s t : State) (q z : Request) : Prop where
  state : ptr s = ptr t
  input : arg s = arg t
  stack : s.sp = t.sp
  tx : q.tx = z.tx
  entries : q.entries = z.entries
  index : q.index = z.index
  capacity : q.capacity = z.capacity
  head : q.head = z.head
  used : q.used = z.used
  probe : insert q = insert z
  cells : q.cells = z.cells
  eviction : full q → dropRequest q = dropRequest z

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
    Discv5.Baseline.Equal IdxAdd.ARM64.requirements ∧
    Discv5.Baseline.Equal McDropTail.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q =>
    (∀ u, Run b s u q → u = t) ∧
    ∃ records, Observed b s q s t (route q) records ∧
      (records.map Record.cost).sum ≤ 1680 + 2016*q.capacity + 4*q.tx)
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
    IdxAdd.ARM64.requirements.timing ∧ McDropTail.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.McPut.ARM64
