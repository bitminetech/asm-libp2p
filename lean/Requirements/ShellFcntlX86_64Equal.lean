import Models.ShellFcntlX86_64Contract
namespace Libp2p.ShellFcntl.X86_64
open X86
open PeerRelease.X86_64 (Rights)

def Output (s t : Cpu) (prior mode : ShellFcntl.Flags) (last : Option (BitVec 32)) (rc err : BitVec 32) :=
  t.regs.rax = 0 ∧ t.mem.readSize .q (output s) = (reference (initial s) prior rc err).result ∧
  mode = (reference (initial s) prior rc err).flags ∧
  last = (reference (initial s) prior rc err).error

def Footprint (s t : Cpu) :=
  ∀ x, ¬owned s x → t.mem.read x = s.mem.read x

def Bound (r : Rights) (b : Word) (s v t : Cpu) :=
  (before b s).length + 1 + (after b s).length ≤ 14 ∧
  ∀ z, Segment r b v (after b s) z → z = t

def Results (post : Rights → Word → Cpu → Cpu → Cpu → ShellFcntl.Flags → ShellFcntl.Flags → Option (BitVec 32) →
    BitVec 32 → BitVec 32 → Prop) : Prop :=
  ∀ r b s prior, Boundary r b s →
    ∃ u, Segment r b s (before b s) u ∧ Ready r b u ((initial s)) ∧
      (∀ w, Segment r b s (before b s) w → w = u) ∧
      ∀ v rc err mode last, Reply u v rc err (initial s) prior mode last →
        ∃ t, Segment r b v (after b s) t ∧ post r b s v t prior mode last rc err

def ReferenceClaim := Results (fun _ _ s _ t p m l rc err => Output s t p m l rc err)
def ABIClaim := Results (fun _ _ s _ t _ _ _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ _ s _ t _ _ _ _ _ => Footprint s t)
def TerminationClaim := Results (fun r b s v t _ _ _ _ _ => Bound r b s v t)
def EffectsClaim := Results (fun _ _ s _ t p m l rc err =>
  Preserved s t ∧ Output s t p m l rc err ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun _ b s _ _ _ _ _ _ _ =>
    ∀ y : Cpu, frame y = frame s → socketPtr y = socketPtr s →
      commandPtr y = commandPtr s → valuePtr y = valuePtr s → output y = output s →
      y.regs.rsp = s.regs.rsp → initial y = initial s →
      before b s = before b y ∧ (initial s) = (initial y) ∧ after b s = after b y)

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

end Libp2p.ShellFcntl.X86_64
