import Models.ShellWsaEndX86_64Contract
namespace Libp2p.ShellWsaEnd.X86_64
open X86
open PeerRelease.X86_64 (Rights)

def Output (s t : Cpu) (refs more : Nat) (rc : BitVec 32) :=
  t.regs.rax = (reference refs rc).status ∧
  t.mem.readSize .q (field s) = (reference refs rc).started ∧
  more = (reference refs rc).references

def Footprint (s t : Cpu) (rc : BitVec 32) :=
  ∀ x, ¬privateBytes s x →
    (rc ≠ 0 ∨ ¬VarintPut.X86_64.Region (field s) 8 x) →
    t.mem.read x = s.mem.read x

def Bound (r : Rights) (b : Word) (s v t : Cpu) (rc : BitVec 32) :=
  (before b s).length + 1 + (after b s rc).length ≤ 12 ∧
  ∀ z, Segment r b v (after b s rc) z → z = t

/-- The wrapper reaches WSACleanup exactly when started. The
    continuation must work for every permitted result and volatile state. -/
def Results (post : Rights → Word → Cpu → Cpu → Cpu → Nat → Nat → BitVec 32 → Prop) : Prop :=
  ∀ r b s refs, Boundary r b s →
    (initial s = 1 → 0 < refs) →
    (request (initial s) = .finish →
      ∃ t, Segment r b s (skipped b s) t ∧ Preserved s t ∧
        t.regs.rax = (idle refs).status ∧ t.mem.readSize .q (field s) = (idle refs).started ∧
        refs = (idle refs).references ∧
        (∀ x, ¬privateBytes s x → t.mem.read x = s.mem.read x) ∧
        (skipped b s).length ≤ 12 ∧ (∀ z, Segment r b s (skipped b s) z → z = t) ∧
        ∀ y : Cpu, y.regs.rsp = s.regs.rsp → y.regs.rdi = s.regs.rdi →
          initial y = initial s → skipped b y = skipped b s ∧ request (initial y) = .finish) ∧
    (request (initial s) = .cleanup →
    ∃ u, Segment r b s (before b s) u ∧ Ready r b u ∧ 0 < refs ∧
      (∀ w, Segment r b s (before b s) w → w = u) ∧
      ∀ v rc more, Reply u v rc refs more →
        ∃ t, Segment r b v (after b s rc) t ∧ post r b s v t refs more rc)

def ReferenceClaim := Results (fun _ _ s _ t refs more rc => Output s t refs more rc)
def ABIClaim := Results (fun _ _ s _ t _ _ _ => Preserved s t)
def MemoryClaim := Results (fun _ _ s _ t _ _ rc => Footprint s t rc)
def TerminationClaim := Results (fun r b s v t _ _ rc => Bound r b s v t rc)
def EffectsClaim := Results (fun _ _ s _ t refs more rc =>
  Preserved s t ∧ Output s t refs more rc ∧ Footprint s t rc)

def PublicTraceClaim : Prop :=
  Results (fun _ b s _ _ _ _ rc =>
    ∀ y : Cpu, y.regs.rsp = s.regs.rsp → y.regs.rdi = s.regs.rdi →
      initial y = initial s → before b s = before b y ∧ request (initial s) = request (initial y) ∧ after b s rc = after b y rc)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .mov _ _ _ | .bin .cmp _ _ _ | .jcc .e _ | .call (.rel _) | .jcc .ne _ | .ret => true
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

end Libp2p.ShellWsaEnd.X86_64
