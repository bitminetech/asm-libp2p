import Requirements.PeerDownARM64Publication
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev DropTrace := GossipPeerDown.ARM64.DropTrace
abbrev Plan := GossipPeerDown.ARM64.Plan

structure Checkpoints where
  gossipIn : State
  gossipOut : State
  reserveIn : State
  reservedOut : State
  publishIn : State
  published : State
  job : State
  notifyOut : State
  detached : State
  decided : State
  releaseIn : State
  closed : State

def Execution (c : Call) (s : State) (xs : DropTrace) (plan : Plan)
    (d : Checkpoints) (u : State) :=
  Segment c.base s (lead c) d.gossipIn ∧
  GossipPeerDown.ARM64.Execution c.gossip d.gossipIn xs plan d.gossipOut ∧
  PublishRun c d.gossipOut d.reserveIn d.reservedOut d.publishIn d.published d.job d.notifyOut ∧
  CloseRun c d.notifyOut d.detached d.decided d.releaseIn d.closed u

def entrySpill0 (c : Call) (s : State) := poke s.mem (c.frame) (s.readReg64 .x29)
def entrySpill1 (c : Call) (s : State) := poke (entrySpill0 c s) (c.frame+8) (c.caller)
def entrySpill2 (c : Call) (s : State) := poke (entrySpill1 c s) (c.frame+16) (c.a.state)
def entrySpill3 (c : Call) (s : State) := poke (entrySpill2 c s) (c.frame+24) (c.a.request)
def entrySpill4 (c : Call) (s : State) := poke (entrySpill3 c s) (c.frame+32) (c.a.actions)
def entrySpill5 (c : Call) (s : State) := poke (entrySpill4 c s) (c.frame+40) (c.a.peer)

def Value (c : Call) (s : State) (d : Checkpoints) (u : State) :=
  d.gossipIn.mem = entrySpill5 c s ∧ d.gossipIn.fpsr = s.fpsr ∧
  GossipPeerDown.ARM64.Value c.gossip d.gossipIn d.gossipOut ∧
  PublishValue c d.gossipOut d.reserveIn d.reservedOut d.publishIn d.published d.job d.notifyOut ∧
  CloseValue c d.notifyOut d.detached d.decided d.releaseIn u

def Nested (c : Call) (plan : Plan) (d : Checkpoints) :=
  GossipPeerDown.ARM64.Boundary c.gossip d.gossipIn ∧
  GossipPeerDown.ARM64.NestedAll c.gossip plan c.a.child.cell c.a.child.topic c.a.q.departure.rows ∧
  PublishEntry c d.reserveIn d.job ∧
  CloseEntry c d.releaseIn

def localSteps (c : Call) :=
  (lead c).length + (prepareActionEvents c).length +
  (if ShellEvent.Fits c.a.q.action then (acceptedEvents c).length + (publishEvents c).length +
    (copyJobEvents c).length else (skippedEvents c).length) +
  (unlinkEvents c).length + (choice c).length +
  (if retained c.a.q then (retainEvents c).length else (releaseJobEvents c).length) +
  (restore c).length

def Bounded (c : Call) (xs : DropTrace) (plan : Plan) (d : Checkpoints) :=
  localSteps c ≤ 61 ∧ GossipPeerDown.ARM64.Bounded c.gossip xs plan ∧
  (ShellEvent.ARM64.events (c.base-88544) d.reserveIn c.a.q.action).length ≤ 59 ∧
  (ShellEvent.Fits c.a.q.action →
    (Copy.ARM64.callTrace (c.base-90320) d.job).length ≤ 38 + 8 * c.a.q.id.length) ∧
  (¬retained c.a.q →
    (PeerRelease.ARM64.events (c.base-57824) d.releaseIn c.a.q.release).length ≤ 6 * c.a.q.release.count + 7)

def Results (post : Call → State → DropTrace → Plan → Checkpoints → State → Prop) :=
  ∀ c s, Boundary c s → ∃ xs plan d u, Execution c s xs plan d u ∧ post c s xs plan d u

def PublicTraceClaim : Prop := ∀ c s t, Boundary c s → Boundary c t →
  ∃ xs plan d f u v, Execution c s xs plan d u ∧ Execution c t xs plan f v ∧
    ShellEvent.ARM64.events (c.base-88544) d.reserveIn c.a.q.action = ShellEvent.ARM64.events (c.base-88544) f.reserveIn c.a.q.action ∧
    (ShellEvent.Fits c.a.q.action → Copy.ARM64.callTrace (c.base-90320) d.job = Copy.ARM64.callTrace (c.base-90320) f.job) ∧
    (¬retained c.a.q → PeerRelease.ARM64.events (c.base-57824) d.releaseIn c.a.q.release = PeerRelease.ARM64.events (c.base-57824) f.releaseIn c.a.q.release)

def ReferenceClaim : Prop := Results (fun c s _ _ d u => Value c s d u)
def ABIClaim : Prop := Results (fun _ s _ _ _ u => ScoreMeshLeave.ARM64.ABI s u)
def MemoryClaim : Prop := Results (fun c s _ plan d u =>
  Same c s u.mem ∧ Nested c plan d)
def TerminationClaim : Prop := Results (fun c s xs plan d u =>
  Bounded c xs plan d ∧ ∀ ys other f v, Execution c s ys other f v → v = u)
def DisclosureClaim : Prop := Results (fun c s _ _ d u =>
  Value c s d u ∧ Same c s u.mem)
def EffectsClaim : Prop := Results (fun c s _ _ d u =>
  ScoreMeshLeave.ARM64.ABI s u ∧ Value c s d u)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .bitfield .W64 .UBFM _ _ _ _
  | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 _ _ _ | .b _
  | .bl _ | .ret .lr => true
  | _ => false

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
    GossipPeerDown.ARM64.requirements.timing ∧ ActionReserve.ARM64.requirements.timing ∧
    Copy.ARM64.requirements.timing ∧ PeerRelease.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim


end Libp2p.PeerDown.ARM64
