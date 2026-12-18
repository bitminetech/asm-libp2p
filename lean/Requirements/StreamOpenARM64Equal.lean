import Models.StreamOpenARM64Contract

namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open scoped Classical

def timingSafe : Instr → Bool
  | .logicalImm .W64 .ANDS .xzr _ _ | .adr false _ _
  | .bitfield .W64 .UBFM _ _ 32 31 | .bitfield .W64 .UBFM _ _ 32 63
  | .cbz .W64 true _ _ | .bCond .EQ _ | .bCond .NE _ | .b _
  | .moveWide .W64 .MOVN _ _ _ | .addSubShift .W64 .SUBS _ _ _ .LSL 0 => true
  | ins => StreamNew.ARM64.timingSafe ins

def budget (q : Request) : Block → Nat
  | .code xs => xs.length
  | .alloc => 1350 + 11*(create q).table.heads.length
  | .greet => 2700 + 6*(hello q).bytes.length + 6*(hello q).frame.length
  | .offer => 4600
  | .dispose => 2000 + 942*q.cleanup.reset.nodes.length
  | .drop => 922

def WithinBudget (b : Word) (q : Request) (u v : State) : Block → Prop
  | .code xs => xs.length ≤ budget q (.code xs)
  | .alloc => StreamNew.ARM64.cost (b-72256) u (create q) ≤ budget q .alloc
  | .greet => ∀ x y z w, StreamMsOut.ARM64.Path (b-70608) u x y z w v (hello q) →
      StreamMsOut.ARM64.steps (b-70608) u x z (hello q) ≤ budget q .greet
  | .offer => StreamPropose.ARM64.Bounded (b-71056) u v q.offer
  | .dispose => ∃ records,
      StreamFree.ARM64.Observed (b-912) u q.cleanup u v (StreamFree.ARM64.route q.cleanup) records ∧
      (records.map StreamFree.ARM64.Record.cost).sum ≤ budget q .dispose
  | .drop => (HeapFree.ARM64.events (b-104592) u q.unused).length ≤ budget q .drop

def Bounded (b : Word) (s : State) (q : Request) (u v : State) : List Block → Nat → Prop
  | [], n => u = v ∧ n = 0
  | k::ks, n => ∃ t m, Piece b s q u t k ∧ WithinBudget b q u t k ∧
      Bounded b s q t v ks m ∧ n = budget q k + m

def changeBytes (q : Request) (bytes : List Byte) : Request :=
  {q with offer := {q.offer with bytes := bytes}}

def SameEvents (b : Word) (s t : State) (q z : Request) (u v x y : State) : Block → Prop
  | .code xs => xs.map (event b s q) = xs.map (event b t z)
  | .alloc =>
      (StreamNew.ARM64.stages (create q)).map (StreamNew.ARM64.event (b-72256) u (create q)) =
      (StreamNew.ARM64.stages (create z)).map (StreamNew.ARM64.event (b-72256) v (create z)) ∧
      StreamNew.ARM64.lookupTrace (b-72256) u (create q) = StreamNew.ARM64.lookupTrace (b-72256) v (create z)
  | .greet => ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄,
      StreamMsOut.ARM64.Path (b-70608) u a₁ a₂ a₃ a₄ x (hello q) ∧
      StreamMsOut.ARM64.Path (b-70608) v b₁ b₂ b₃ b₄ y (hello z) ∧
      StreamMsOut.ARM64.events (b-70608) u a₁ a₃ (hello q) = StreamMsOut.ARM64.events (b-70608) v b₁ b₃ (hello z)
  | .offer => StreamPropose.ARM64.SameTrace (b-71056) u v q.offer z.offer
  | .dispose => ∃ records,
      StreamFree.ARM64.Observed (b-912) u q.cleanup u x (StreamFree.ARM64.route q.cleanup) records ∧
      StreamFree.ARM64.Observed (b-912) v z.cleanup v y (StreamFree.ARM64.route z.cleanup) records
  | .drop => HeapFree.ARM64.events (b-104592) u q.unused = HeapFree.ARM64.events (b-104592) v z.unused

def Matched (b : Word) (s t : State) (q z : Request) (u v x y : State) : List Block → Prop
  | [] => u = x ∧ v = y
  | k::ks => ∃ j l, Piece b s q u j k ∧ Piece b t z v l k ∧
      SameEvents b s t q z u v j l k ∧ Matched b s t q z j l x y ks

def PublicTraceClaim : Prop := ∀ b s t q bytes,
  CallBoundary b s q → q.offer.bytes.length = bytes.length →
  CallBoundary b t (changeBytes q bytes) →
  ptr s = ptr t → arg s = arg t → out s = out t → s.sp = t.sp →
  ∃ x y, Run b s x q ∧ Run b t y (changeBytes q bytes) ∧
    Matched b s t q (changeBytes q bytes) s t x y (route q)

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ t.mem = result b s q ∧ Correct q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal StreamNew.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamMsOut.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamPropose.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamFree.ARM64.requirements ∧
    Discv5.Baseline.Equal HeapFree.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q => (∀ u, Run b s u q → u = t) ∧
    Bounded b s q s t (route q) ((route q).map (budget q)).sum)
def DisclosureClaim : Prop := ReferenceClaim
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Correct q)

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
    StreamNew.ARM64.requirements.timing ∧
    StreamMsOut.ARM64.requirements.timing ∧
    StreamPropose.ARM64.requirements.timing ∧
    StreamFree.ARM64.requirements.timing ∧
    HeapFree.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamOpen.ARM64
