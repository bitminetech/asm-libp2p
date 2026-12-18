import Models.QOpenedX86_64Contract

namespace Libp2p.QOpened.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical
local instance statementPlacement : Stream.X86_64.Placement := streamPlacement
local instance statementResetPlacement : QReset.X86_64.Placement := qResetPlacement


def timingSafe (ins : Instr) : Bool :=
  match ins.op with
  | .jmp (.rel _) | .shift .shr .q _ (.imm8 32) | .bin .cmp .q _ _ => true
  | _ => StreamNew.X86_64.timingSafe ins

def budget (q : Request) : Block → Nat
  | .code xs => xs.length
  | .lookup => 48
  | .cancel => 65 + 942*q.abort.reset.nodes.length
  | .resolve => (QConnOf.X86_64.path q.lookup).length
  | .create => 1350 + 11*q.create.table.heads.length
  | .reject => 36
  | .bind => (QStreamBind.X86_64.path q.binding).length

def WithinBudget (b : Word) (q : Request) (u : Cpu) : Block → Prop
  | .code xs => xs.length ≤ budget q (.code xs)
  | .lookup => (Stream.X86_64.trace (b-81584) u q.streams).length ≤ budget q .lookup
  | .cancel => (StreamAbort.X86_64.events (b-46640) u q.abort).length ≤ budget q .cancel
  | .resolve => (QConnOf.X86_64.callTrace (b-1696) u q.lookup).length ≤ budget q .resolve
  | .create => (StreamNew.X86_64.cost (b-49520) u q.create) ≤ budget q .create
  | .reject => (QReset.X86_64.fullTrace (b-1984) u (reset q)).length ≤ budget q .reject
  | .bind => (QStreamBind.X86_64.callTrace (b-1456) u q.binding).length ≤ budget q .bind

def Bounded (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Nat → Prop
  | [], n => u = v ∧ n = 0
  | k::ks, n => ∃ t m, Piece r b s q u t k ∧ WithinBudget b q u k ∧
      Bounded r b s q t v ks m ∧ n = budget q k + m

def SameEvents (b : Word) (s t : Cpu) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => xs.map (event b s q) = xs.map (event b t q)
  | .lookup => Stream.X86_64.trace (b-81584) u q.streams = Stream.X86_64.trace (b-81584) v q.streams
  | .cancel => StreamAbort.X86_64.events (b-46640) u q.abort = StreamAbort.X86_64.events (b-46640) v q.abort
  | .resolve => QConnOf.X86_64.callTrace (b-1696) u q.lookup = QConnOf.X86_64.callTrace (b-1696) v q.lookup
  | .create => (StreamNew.X86_64.stages q.create).map (StreamNew.X86_64.event (b-49520) u q.create) =
        (StreamNew.X86_64.stages q.create).map (StreamNew.X86_64.event (b-49520) v q.create) ∧
      StreamNew.X86_64.lookupTrace (b-49520) u q.create = StreamNew.X86_64.lookupTrace (b-49520) v q.create
  | .reject => QReset.X86_64.fullTrace (b-1984) u (reset q) = QReset.X86_64.fullTrace (b-1984) v (reset q)
  | .bind => QStreamBind.X86_64.callTrace (b-1456) u q.binding = QStreamBind.X86_64.callTrace (b-1456) v q.binding

def Matched (r : Rights) (b : Word) (s t : Cpu) (q : Request) (u v x y : Cpu) : List Block → Prop
  | [] => u = x ∧ v = y
  | k::ks => ∃ j l, Piece r b s q u j k ∧ Piece r b t q v l k ∧
      SameEvents b s t q u v k ∧ Matched r b s t q j l x y ks

def PublicTraceClaim : Prop := ∀ r b s t q,
  Boundary r b s q → Boundary r b t q →
  ptr s = ptr t → arg s = arg t → out s = out t → s.regs.rsp = t.regs.rsp →
  ∃ x y, Run r b s x q ∧ Run r b t y q ∧ Matched r b s t q s t x y (route q)

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q ∧ Correct q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal Stream.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamAbort.X86_64.requirements ∧
    Discv5.Baseline.Equal QConnOf.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamNew.X86_64.requirements ∧
    Discv5.Baseline.Equal QReset.X86_64.requirements ∧
    Discv5.Baseline.Equal QStreamBind.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (∀ u, Run r b s u q → u = t) ∧
    Bounded r b s q s t (route q) ((route q).map (budget q)).sum)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = result b s q ∧ Correct q)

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
    Stream.X86_64.requirements.timing ∧
    StreamAbort.X86_64.requirements.timing ∧
    QConnOf.X86_64.requirements.timing ∧
    StreamNew.X86_64.requirements.timing ∧
    QReset.X86_64.requirements.timing ∧
    QStreamBind.X86_64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QOpened.X86_64
