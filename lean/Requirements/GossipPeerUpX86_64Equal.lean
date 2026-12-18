import Models.GossipPeerUpX86_64Contract

namespace Libp2p.GossipPeerUp.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

abbrev timingSafe := StreamNew.X86_64.timingSafe

def budget (q : Request) : Block → Nat
  | .code xs => xs.length
  | .lookup => DwRing.X86_64.path.length
  | .wipe => 18 + 6 * bytes q
  | .attempt => ((StreamOpen.X86_64.route q.stream).map (StreamOpen.X86_64.budget q.stream)).sum
  | .resolve => StreamIndex.X86_64.path.length

def WithinBudget (r : Rights) (b : Word) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => xs.length ≤ budget q (.code xs)
  | .lookup => DwRing.X86_64.path.length ≤ budget q .lookup
  | .wipe => (Zero.X86_64.trace u).length ≤ budget q .wipe
  | .attempt => StreamOpen.X86_64.Bounded r (b+54800) u q.stream u v (StreamOpen.X86_64.route q.stream)
      ((StreamOpen.X86_64.route q.stream).map (StreamOpen.X86_64.budget q.stream)).sum
  | .resolve => StreamIndex.X86_64.path.length ≤ budget q .resolve

def Bounded (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Nat → Prop
  | [], n => u = v ∧ n = 0
  | k::ks, n => ∃ t m, Piece r b s q u t k ∧ WithinBudget r b q u t k ∧
      Bounded r b s q t v ks m ∧ n = budget q k + m

def changeBytes (q : Request) (payload : List Byte) : Request :=
  {q with stream := StreamOpen.X86_64.changeBytes q.stream payload}

def SameEvents (r : Rights) (b : Word) (s t : Cpu) (q z : Request) (u v x y : Cpu) : Block → Prop
  | .code xs => xs.map (event b s q) = xs.map (event b t z)
  | .lookup => DwRing.X86_64.callTrace (b-3728) u = DwRing.X86_64.callTrace (b-3728) v
  | .wipe => Zero.X86_64.trace u = Zero.X86_64.trace v
  | .attempt => StreamOpen.X86_64.Matched r (b+54800) u v q.stream z.stream u v x y
      (StreamOpen.X86_64.route q.stream)
  | .resolve => StreamIndex.X86_64.callTrace (b-23248) u = StreamIndex.X86_64.callTrace (b-23248) v

def Matched (r : Rights) (b : Word) (s t : Cpu) (q z : Request) (u v x y : Cpu) : List Block → Prop
  | [] => u = x ∧ v = y
  | k::ks => ∃ j l, Piece r b s q u j k ∧ Piece r b t z v l k ∧
      SameEvents r b s t q z u v j l k ∧ Matched r b s t q z j l x y ks

def PublicTraceClaim : Prop := ∀ r b s t q bytes,
  Boundary r b s q → q.stream.offer.bytes.length = bytes.length →
  Boundary r b t (changeBytes q bytes) →
  ptr s = ptr t → arg s = arg t → s.regs.rsp = t.regs.rsp →
  ∃ x y, Run r b s x q ∧ Run r b t y (changeBytes q bytes) ∧
    Matched r b s t q (changeBytes q bytes) s t x y (route q)

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q → ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q ∧ Correct q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal DwRing.X86_64.requirements ∧
    Discv5.Baseline.Equal Zero.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamOpen.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamIndex.X86_64.requirements)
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
    DwRing.X86_64.requirements.timing ∧
    Zero.X86_64.requirements.timing ∧
    StreamOpen.X86_64.requirements.timing ∧
    StreamIndex.X86_64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GossipPeerUp.X86_64
