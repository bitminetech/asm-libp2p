import Models.ShellNoConnresetX86_64Contract
namespace Libp2p.ShellNoConnreset.X86_64
open X86
open PeerRelease.X86_64 (Rights)

def Output (t : Cpu) (prior mode : Bool) (last : Option (BitVec 32)) (rc err : BitVec 32) :=
  t.regs.rax = (reference prior rc err).status ∧ mode = (reference prior rc err).reportUnreachable ∧
  last = (reference prior rc err).error

def Footprint (s t : Cpu) :=
  ∀ x, ¬privateBytes s x → t.mem.read x = s.mem.read x

def Bound (r : Rights) (b : Word) (s v t : Cpu) (rc : BitVec 32) :=
  (before b s).length + 1 + (after b s rc).length ≤ 21 ∧
  ∀ z, Segment r b v (after b s rc) z → z = t

def Results (post : Rights → Word → Cpu → Cpu → Cpu → Bool → Bool → Option (BitVec 32) →
    BitVec 32 → BitVec 32 → Prop) : Prop :=
  ∀ r b s prior, Boundary r b s →
    ∃ u, Segment r b s (before b s) u ∧ Ready r b u (request (initial s)) ∧
      (∀ w, Segment r b s (before b s) w → w = u) ∧
      ∀ v rc err mode last, Reply u v rc err prior mode last →
        ∃ t, Segment r b v (after b s rc) t ∧ post r b s v t prior mode last rc err

def ReferenceClaim := Results (fun _ _ _ _ t p m l rc err => Output t p m l rc err)
def ABIClaim := Results (fun _ _ s _ t _ _ _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ _ s _ t _ _ _ _ _ => Footprint s t)
def TerminationClaim := Results (fun r b s v t _ _ _ rc _ => Bound r b s v t rc)
def EffectsClaim := Results (fun _ _ s _ t p m l rc err =>
  Preserved s t ∧ Output t p m l rc err ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun _ b s _ _ _ _ _ rc _ =>
    ∀ y : Cpu, y.regs.rsp = s.regs.rsp → y.regs.rdi = s.regs.rdi → initial y = initial s →
      before b s = before b y ∧ request (initial s) = request (initial y) ∧ after b s rc = after b y rc)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .mov _ _ _ | .lea _ _ _ | .call (.rel _) | .jcc .ne _ | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellNoConnreset.X86_64
