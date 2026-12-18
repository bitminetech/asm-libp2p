import Models.OnOpenStreamARM64Contract

namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical
local instance statementPlacement : Peer.ARM64.Placement := peerPlacement


def timingSafe : Instr → Bool
  | .addSubImm .W64 .SUBS .xzr _ _ false => true
  | ins => StreamOpen.ARM64.timingSafe ins

def budget (q : Request) : Block → Nat
  | .code xs => xs.length
  | .lookup => 48
  | .allocate => 2600
  | .copy => 34 + 6 * bytes q
  | .notify => 29
  | .attempt => ((StreamOpen.ARM64.route q.stream).map (StreamOpen.ARM64.budget q.stream)).sum

def WithinBudget (b : Word) (q : Request) (u v : State) : Block → Prop
  | .code xs => xs.length ≤ budget q (.code xs)
  | .lookup => (Peer.ARM64.fullTrace (b-96016) u q.peers).length ≤ budget q .lookup
  | .allocate => (HeapAlloc.ARM64.events (b-656) u q.heap).length ≤ budget q .allocate
  | .copy => (Copy.ARM64.callTrace (b-98288) u).length ≤ budget q .copy
  | .notify => (ShellEvent.ARM64.events (b-96512) u (action q)).length ≤ budget q .notify
  | .attempt => StreamOpen.ARM64.Bounded (b+7168) u q.stream u v (StreamOpen.ARM64.route q.stream)
      ((StreamOpen.ARM64.route q.stream).map (StreamOpen.ARM64.budget q.stream)).sum

def Bounded (b : Word) (s : State) (q : Request) (u v : State) : List Block → Nat → Prop
  | [], n => u = v ∧ n = 0
  | k::ks, n => ∃ t m, Piece b s q u t k ∧ WithinBudget b q u t k ∧
      Bounded b s q t v ks m ∧ n = budget q k + m

def changeBytes (q : Request) (payload : List Byte) : Request :=
  {q with stream := StreamOpen.ARM64.changeBytes q.stream payload}

def SameEvents (b : Word) (s t : State) (q z : Request) (u v x y : State) : Block → Prop
  | .code xs => xs.map (event b s q) = xs.map (event b t z)
  | .lookup => Peer.ARM64.fullTrace (b-96016) u q.peers = Peer.ARM64.fullTrace (b-96016) v z.peers
  | .allocate => HeapAlloc.ARM64.events (b-656) u q.heap = HeapAlloc.ARM64.events (b-656) v z.heap
  | .copy => Copy.ARM64.callTrace (b-98288) u = Copy.ARM64.callTrace (b-98288) v
  | .notify => ShellEvent.ARM64.events (b-96512) u (action q) = ShellEvent.ARM64.events (b-96512) v (action z)
  | .attempt => StreamOpen.ARM64.Matched (b+7168) u v q.stream z.stream u v x y
      (StreamOpen.ARM64.route q.stream)

def Matched (b : Word) (s t : State) (q z : Request) (u v x y : State) : List Block → Prop
  | [] => u = x ∧ v = y
  | k::ks => ∃ j l, Piece b s q u j k ∧ Piece b t z v l k ∧
      SameEvents b s t q z u v j l k ∧ Matched b s t q z j l x y ks

def PublicTraceClaim : Prop := ∀ b s t q bytes,
  CallBoundary b s q → q.stream.offer.bytes.length = bytes.length →
  CallBoundary b t (changeBytes q bytes) →
  ptr s = ptr t → arg s = arg t → out s = out t → s.sp = t.sp →
  ∃ x y, Run b s x q ∧ Run b t y (changeBytes q bytes) ∧
    Matched b s t q (changeBytes q bytes) s t x y (route q)

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ Matches b s t q ∧ Correct q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal Peer.ARM64.requirements ∧
    Discv5.Baseline.Equal HeapAlloc.ARM64.requirements ∧
    Discv5.Baseline.Equal Copy.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamOpen.ARM64.requirements ∧
    Discv5.Baseline.Equal ActionReserve.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q => (∀ u, Run b s u q → u = t) ∧
    Bounded b s q s t (route q) ((route q).map (budget q)).sum)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ ptr t = 0 ∧ Matches b s t q ∧ Correct q)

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
    Peer.ARM64.requirements.timing ∧
    HeapAlloc.ARM64.requirements.timing ∧
    Copy.ARM64.requirements.timing ∧
    StreamOpen.ARM64.requirements.timing ∧
    ActionReserve.ARM64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnOpenStream.ARM64
