import Requirements.ConnTeardownRISCV64Pairs
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def loopSteps (c : Call) : List StreamKill.Request → Nat
  | [] => (readHeadEvents c ++ emptyEvents c).length
  | r::rs => (prepareEvents c r ++ killCallEvents c).length +
      (againEvents c).length + loopSteps c rs

def routeSteps (c : Call) :=
  (testPeerEvents c).length +
  if c.a.q.peer = -1 then
    (flagEvents c).length + if report c.a.q.flags then
      (notifyEvents c).length + (deliveryEvents c).length else 0
  else
    (lookupEvents c).length +
    if c.a.q.primary ≠ word c.a.q.index then (secondaryEvents c).length
    else (initiateEvents c).length + (selectEvents c).length +
      if alternate c.a.q = 0 then (leaveEvents c).length + (afterDownEvents c).length
      else (takeoverEvents c).length + (afterUpEvents c).length

/-- Local retirement counts include every call instruction. The nested
    run predicates bind each invocation to its own callee budget. -/
def localSteps (c : Call) :=
  (leadEvents c).length + loopSteps c c.a.q.streams + routeSteps c +
    (preFree c).length + (postFree c).length + (restoreEvents c).length

def Bounded (c : Call) (tr : Report) :=
  tr.streams.length = c.a.q.streams.length ∧ tr.route.length ≤ 2 ∧
  localSteps c ≤ 150 + 96*c.a.q.streams.length ∧ localSteps c ≤ 24726

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p s u => Value c p s u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal StreamKill.RISCV64.requirements ∧
  Discv5.Baseline.Equal PeerOther.RISCV64.requirements ∧
  Discv5.Baseline.Equal GossipPeerUp.RISCV64.requirements ∧
  Discv5.Baseline.Equal PeerDown.RISCV64.requirements ∧
  Discv5.Baseline.Equal ActionReserve.RISCV64.requirements ∧
  Discv5.Baseline.Equal HeapFree.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  StreamKill.RISCV64.requirements.termination ∧
  PeerOther.RISCV64.requirements.termination ∧
  GossipPeerUp.RISCV64.requirements.termination ∧
  PeerDown.RISCV64.requirements.termination ∧
  ActionReserve.RISCV64.requirements.termination ∧
  HeapFree.RISCV64.requirements.termination ∧
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution c p s other v → v = u
def DisclosureClaim : Prop := Results (fun c p s u => Value c p s u ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (i : instruction) : Bool :=
  match i with
  | .UTYPE (_,_,.LUI) | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
  | .MUL (_,_,_,⟨.Low,.Signed,.Signed⟩) | .LOAD (_,_,_,true,1)
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    StreamKill.RISCV64.requirements.timing ∧
    PeerOther.RISCV64.requirements.timing ∧
    GossipPeerUp.RISCV64.requirements.timing ∧
    PeerDown.RISCV64.requirements.timing ∧
    ActionReserve.RISCV64.requirements.timing ∧
    HeapFree.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnTeardown.RISCV64
