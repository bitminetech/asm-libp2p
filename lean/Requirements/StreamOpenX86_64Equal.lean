import Models.StreamOpenX86_64Contract

namespace Libp2p.StreamOpen.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
open scoped Classical

def timingSafe (ins : Instr) : Bool :=
  match ins.op with
  | .shift .shl .q _ (.imm8 32) => true
  | _ => StreamNew.X86_64.timingSafe ins

def budget (q : Request) : Block → Nat
  | .code xs => xs.length
  | .alloc => 1350 + 11*(create q).table.heads.length
  | .greet => 2700 + 6*(hello q).bytes.length + 6*(hello q).frame.length
  | .offer => 4600
  | .dispose => 2000 + 942*q.cleanup.reset.nodes.length
  | .drop => 930

def WithinBudget (r : Rights) (b : Word) (q : Request) (u v : Cpu) : Block → Prop
  | .code xs => xs.length ≤ budget q (.code xs)
  | .alloc => StreamNew.X86_64.cost (b-77872) u (create q) ≤ budget q .alloc
  | .greet => ∀ x y z w, StreamMsOut.X86_64.Path (queueRights r) (b-76256) u x y z w v (hello q) →
      StreamMsOut.X86_64.steps (b-76256) u x z (hello q) ≤ budget q .greet
  | .offer => StreamPropose.X86_64.Bounded (queueRights r) (b-75728) u v q.offer
  | .dispose => ∃ records,
      StreamFree.X86_64.Observed r (b-928) u q.cleanup u v (StreamFree.X86_64.route q.cleanup) records ∧
      (records.map StreamFree.X86_64.Record.cost).sum ≤ budget q .dispose
  | .drop => (HeapFree.X86_64.events (b-111232) u q.unused).length ≤ budget q .drop

def Bounded (r : Rights) (b : Word) (s : Cpu) (q : Request) (u v : Cpu) : List Block → Nat → Prop
  | [], n => u = v ∧ n = 0
  | k::ks, n => ∃ t m, Piece r b s q u t k ∧ WithinBudget r b q u t k ∧
      Bounded r b s q t v ks m ∧ n = budget q k + m

def changeBytes (q : Request) (bytes : List Byte) : Request :=
  {q with offer := {q.offer with bytes := bytes}}

def SameEvents (r : Rights) (b : Word) (s t : Cpu) (q z : Request) (u v x y : Cpu) : Block → Prop
  | .code xs => xs.map (event b s q) = xs.map (event b t z)
  | .alloc =>
      (StreamNew.X86_64.stages (create q)).map (StreamNew.X86_64.event (b-77872) u (create q)) =
      (StreamNew.X86_64.stages (create z)).map (StreamNew.X86_64.event (b-77872) v (create z)) ∧
      StreamNew.X86_64.lookupTrace (b-77872) u (create q) = StreamNew.X86_64.lookupTrace (b-77872) v (create z)
  | .greet => ∃ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄,
      StreamMsOut.X86_64.Path (queueRights r) (b-76256) u a₁ a₂ a₃ a₄ x (hello q) ∧
      StreamMsOut.X86_64.Path (queueRights r) (b-76256) v b₁ b₂ b₃ b₄ y (hello z) ∧
      StreamMsOut.X86_64.events (b-76256) u a₁ a₃ (hello q) = StreamMsOut.X86_64.events (b-76256) v b₁ b₃ (hello z)
  | .offer => StreamPropose.X86_64.SameTrace (queueRights r) (b-75728) u v q.offer z.offer
  | .dispose => ∃ records,
      StreamFree.X86_64.Observed r (b-928) u q.cleanup u x (StreamFree.X86_64.route q.cleanup) records ∧
      StreamFree.X86_64.Observed r (b-928) v z.cleanup v y (StreamFree.X86_64.route z.cleanup) records
  | .drop => HeapFree.X86_64.events (b-111232) u q.unused = HeapFree.X86_64.events (b-111232) v z.unused

def Matched (r : Rights) (b : Word) (s t : Cpu) (q z : Request) (u v x y : Cpu) : List Block → Prop
  | [] => u = x ∧ v = y
  | k::ks => ∃ j l, Piece r b s q u j k ∧ Piece r b t z v l k ∧
      SameEvents r b s t q z u v j l k ∧ Matched r b s t q z j l x y ks

def PublicTraceClaim : Prop := ∀ r b s t q bytes,
  Boundary r b s q → q.offer.bytes.length = bytes.length →
  Boundary r b t (changeBytes q bytes) →
  ptr s = ptr t → arg s = arg t → out s = out t → s.regs.rsp = t.regs.rsp →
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
    Discv5.Baseline.Equal StreamNew.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamMsOut.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamPropose.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamFree.X86_64.requirements ∧
    Discv5.Baseline.Equal HeapFree.X86_64.requirements)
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
    StreamNew.X86_64.requirements.timing ∧
    StreamMsOut.X86_64.requirements.timing ∧
    StreamPropose.X86_64.requirements.timing ∧
    StreamFree.X86_64.requirements.timing ∧
    HeapFree.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamOpen.X86_64
