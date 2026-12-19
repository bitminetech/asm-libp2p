import Requirements.ConnTeardownX86_64Pairs
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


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

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal StreamKill.X86_64.requirements ∧
  Discv5.Baseline.Equal PeerOther.X86_64.requirements ∧
  Discv5.Baseline.Equal GossipPeerUp.X86_64.requirements ∧
  Discv5.Baseline.Equal PeerDown.X86_64.requirements ∧
  Discv5.Baseline.Equal ActionReserve.X86_64.requirements ∧
  Discv5.Baseline.Equal HeapFree.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  StreamKill.X86_64.requirements.termination ∧
  PeerOther.X86_64.requirements.termination ∧
  GossipPeerUp.X86_64.requirements.termination ∧
  PeerDown.X86_64.requirements.termination ∧
  ActionReserve.X86_64.requirements.termination ∧
  HeapFree.X86_64.requirements.termination ∧
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution rights c s other v → v = u
def DisclosureClaim : Prop := Results (fun c s u => Value c s u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .bin .or .q _ _ | .shift .shl .q _ (.imm8 6)
  | .lea .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
  | .movx .zero .d .b _ _ | .jcc .b _ | .imulr .q _ _ _ | .jcc .ae _ | .bin .cmp .q _ _
  | .shift .shl .q _ (.imm8 27) | .shift .shl .q _ (.imm8 32) | .shift .shr .q _ (.imm8 32)
  | .call (.rel _) | .ret => true
  | _ => false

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
    StreamKill.X86_64.requirements.timing ∧
    PeerOther.X86_64.requirements.timing ∧
    GossipPeerUp.X86_64.requirements.timing ∧
    PeerDown.X86_64.requirements.timing ∧
    ActionReserve.X86_64.requirements.timing ∧
    HeapFree.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnTeardown.X86_64
