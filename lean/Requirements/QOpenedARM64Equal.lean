import Models.QOpenedARM64Contract

namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical
local instance statementPlacement : Stream.ARM64.Placement := streamPlacement


def timingSafe : Instr → Bool
  | .addSubImm .W64 .SUBS .xzr _ _ false | .logicalImm .W64 .AND _ _ 1024
  | .bitfield .W64 .UBFM _ _ 32 63 | .cbz .W64 true _ _ | .bCond .NE _ | .b _ => true
  | ins => StreamNew.ARM64.timingSafe ins

def budget (q : Request) : Block → Nat
  | .code xs => xs.length
  | .lookup => 48
  | .cancel => 65 + 942*q.abort.reset.nodes.length
  | .resolve => (QConnOf.ARM64.path q.lookup).length
  | .create => 1350 + 11*q.create.table.heads.length
  | .reject => 36
  | .bind => (QStreamBind.ARM64.path q.binding).length

def WithinBudget (b : Word) (q : Request) (u : State) : Block → Prop
  | .code xs => xs.length ≤ budget q (.code xs)
  | .lookup => (Stream.ARM64.fullTrace (b-78000) u q.streams).length ≤ budget q .lookup
  | .cancel => (StreamAbort.ARM64.events (b-44048) u q.abort).length ≤ budget q .cancel
  | .resolve => (QConnOf.ARM64.callTrace (b-1856) u q.lookup).length ≤ budget q .resolve
  | .create => (StreamNew.ARM64.cost (b-47008) u q.create) ≤ budget q .create
  | .reject => (QReset.ARM64.fullTrace (b-2176) u (reset q)).length ≤ budget q .reject
  | .bind => (QStreamBind.ARM64.callTrace (b-1568) u q.binding).length ≤ budget q .bind

def Bounded (b : Word) (s : State) (q : Request) (u v : State) : List Block → Nat → Prop
  | [], n => u = v ∧ n = 0
  | k::ks, n => ∃ t m, Piece b s q u t k ∧ WithinBudget b q u k ∧
      Bounded b s q t v ks m ∧ n = budget q k + m

def SameEvents (b : Word) (s t : State) (q : Request) (u v : State) : Block → Prop
  | .code xs => xs.map (event b s q) = xs.map (event b t q)
  | .lookup => Stream.ARM64.fullTrace (b-78000) u q.streams = Stream.ARM64.fullTrace (b-78000) v q.streams
  | .cancel => StreamAbort.ARM64.events (b-44048) u q.abort = StreamAbort.ARM64.events (b-44048) v q.abort
  | .resolve => QConnOf.ARM64.callTrace (b-1856) u q.lookup = QConnOf.ARM64.callTrace (b-1856) v q.lookup
  | .create => (StreamNew.ARM64.stages q.create).map (StreamNew.ARM64.event (b-47008) u q.create) =
        (StreamNew.ARM64.stages q.create).map (StreamNew.ARM64.event (b-47008) v q.create) ∧
      StreamNew.ARM64.lookupTrace (b-47008) u q.create = StreamNew.ARM64.lookupTrace (b-47008) v q.create
  | .reject => QReset.ARM64.fullTrace (b-2176) u (reset q) = QReset.ARM64.fullTrace (b-2176) v (reset q)
  | .bind => QStreamBind.ARM64.callTrace (b-1568) u q.binding = QStreamBind.ARM64.callTrace (b-1568) v q.binding

def Matched (b : Word) (s t : State) (q : Request) (u v x y : State) : List Block → Prop
  | [] => u = x ∧ v = y
  | k::ks => ∃ j l, Piece b s q u j k ∧ Piece b t q v l k ∧
      SameEvents b s t q u v k ∧ Matched b s t q j l x y ks

def PublicTraceClaim : Prop := ∀ b s t q,
  CallBoundary b s q → CallBoundary b t q →
  ptr s = ptr t → arg s = arg t → out s = out t → s.sp = t.sp →
  ∃ x y, Run b s x q ∧ Run b t y q ∧ Matched b s t q s t x y (route q)

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => arg t = 0 ∧ t.mem = result b s q ∧ Correct q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal Stream.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamAbort.ARM64.requirements ∧
    Discv5.Baseline.Equal QConnOf.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamNew.ARM64.requirements ∧
    Discv5.Baseline.Equal QReset.ARM64.requirements ∧
    Discv5.Baseline.Equal QStreamBind.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q => (∀ u, Run b s u q → u = t) ∧
    Bounded b s q s t (route q) ((route q).map (budget q)).sum)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ arg t = 0 ∧ t.mem = result b s q ∧ Correct q)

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
    Stream.ARM64.requirements.timing ∧
    StreamAbort.ARM64.requirements.timing ∧
    QConnOf.ARM64.requirements.timing ∧
    StreamNew.ARM64.requirements.timing ∧
    QReset.ARM64.requirements.timing ∧
    QStreamBind.ARM64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QOpened.ARM64
