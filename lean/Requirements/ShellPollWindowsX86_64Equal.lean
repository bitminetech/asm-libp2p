import Models.ShellPollWindowsX86_64Contract
namespace Libp2p.ShellPollWindows.X86_64
open X86
open PeerRelease.X86_64 (Rights)

def Output (s v t : Cpu) (rc : BitVec 32) :=
  t.regs.rax = 0 ∧ t.mem.readSize .q (output s) = (reference (initial s) rc).ready ∧
  Answer (initial s) rc (v.mem.readSize .q) ∧
  ∀ x, records (initial s) x → t.mem.read x = v.mem.read x

def Footprint (s t : Cpu) :=
  ∀ x, ¬owned s x → t.mem.read x = s.mem.read x

def Bound (r : Rights) (b : Word) (s y t : Cpu) (rc : BitVec 32) :=
  (before b s).length + 1 + (if rc.getLsbD 31 then (fallback b s).length + 1 else 0)
      + (after b s (rc.getLsbD 31)).length ≤ 20 ∧
  ∀ z, Segment r b y (after b s (rc.getLsbD 31)) z → z = t

abbrev Post := Rights → Word → Cpu → Cpu → Cpu → Cpu → BitVec 32 → Prop

def Done (post : Post) (r : Rights) (b : Word) (s v y : Cpu) (rc : BitVec 32) :=
  ∃ t, Segment r b y (after b s (rc.getLsbD 31)) t ∧ post r b s v y t rc

def Results (post : Post) : Prop :=
  ∀ r b s, Boundary r b s →
    ∃ u, Segment r b s (before b s) u ∧ Ready r b s u (initial s) ∧
      (∀ w, Segment r b s (before b s) w → w = u) ∧
      ∀ v rc, Reply u v (initial s) rc →
        if rc.getLsbD 31 then
          ∃ w ms, (reference (initial s) rc).delay = some ms ∧ Segment r b v (fallback b s) w ∧
            DelayReady r b w ms ∧ (∀ z, Segment r b v (fallback b s) z → z = w) ∧
            ∀ y, Native w y (fun _ => False) → Done post r b s v y rc
        else (reference (initial s) rc).delay = none ∧ Done post r b s v v rc

def ReferenceClaim := Results (fun _ _ s v _ t rc => Output s v t rc)
def ABIClaim := Results (fun _ _ s _ _ t _ => Preserved s t)
def MemoryClaim := Results (fun _ _ s _ _ t _ => Footprint s t)
def TerminationClaim := Results (fun r b s _ y t rc => Bound r b s y t rc)
def EffectsClaim := Results (fun _ _ s v _ t rc =>
  Preserved s t ∧ Output s v t rc ∧ Footprint s t)

def PublicTraceClaim : Prop :=
  Results (fun _ b s _ _ _ rc =>
    ∀ y : Cpu, y.regs.rsp = s.regs.rsp → countPtr y = countPtr s → timeoutPtr y = timeoutPtr s →
      output y = output s → initial y = initial s →
      before b s = before b y ∧ fallback b s = fallback b y ∧
      reference (initial s) rc = reference (initial y) rc ∧
      after b s (rc.getLsbD 31) = after b y (rc.getLsbD 31))

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .mov _ _ _ | .lea _ _ _ | .call (.rel _) | .jcc .ns _ | .ret => true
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

end Libp2p.ShellPollWindows.X86_64
