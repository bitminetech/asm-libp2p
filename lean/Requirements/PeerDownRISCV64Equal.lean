import Requirements.PeerDownRISCV64Publication
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)


abbrev DropTrace := GossipPeerDown.RISCV64.DropTrace
abbrev Plan := GossipPeerDown.RISCV64.Plan

structure Checkpoints where
  gossipIn : Machine
  gossipOut : Machine
  reserveIn : Machine
  reservedOut : Machine
  publishIn : Machine
  published : Machine
  job : Machine
  notifyOut : Machine
  detached : Machine
  decided : Machine
  releaseIn : Machine
  closed : Machine

def Execution (p : Mapping) (c : Call) (s : Machine) (xs : DropTrace) (plan : Plan)
    (d : Checkpoints) (u : Machine) :=
  Segment c.base c.caller s (lead c) d.gossipIn ∧
  GossipPeerDown.RISCV64.Execution p c.gossip d.gossipIn xs plan d.gossipOut ∧
  PublishRun p c d.gossipOut d.reserveIn d.reservedOut d.publishIn d.published d.job d.notifyOut ∧
  CloseRun p c d.notifyOut d.detached d.decided d.releaseIn d.closed u

def entrySaved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+88) c.caller
def entrySpills (c : Call) (p : Mapping) (s : Machine) := (storeWord p (storeWord p (storeWord p (storeWord p (entrySaved c p s) (c.frame+48) c.a.state) (c.frame+56) c.a.request) (c.frame+64) c.a.actions) (c.frame+72) c.a.peer)

def Value (p : Mapping) (c : Call) (s : Machine) (d : Checkpoints) (u : Machine) :=
  d.gossipIn.mem = (entrySpills c p s).mem ∧ controls d.gossipIn = controls s ∧
  GossipPeerDown.RISCV64.Value p c.gossip d.gossipIn d.gossipOut ∧
  PublishValue p c d.gossipOut d.reserveIn d.reservedOut d.publishIn d.published d.job d.notifyOut ∧
  CloseValue p c d.notifyOut d.detached d.decided d.releaseIn u

def Nested (p : Mapping) (c : Call) (plan : Plan) (d : Checkpoints) :=
  GossipPeerDown.RISCV64.Boundary c.gossip p d.gossipIn ∧
  GossipPeerDown.RISCV64.NestedAll c.gossip plan c.a.child.cell c.a.child.topic c.a.q.departure.rows ∧
  PublishEntry p c d.reserveIn d.job ∧
  CloseEntry p c d.releaseIn

def localSteps (c : Call) :=
  (lead c).length + (prepareActionEvents c).length +
  (if ShellEvent.Fits c.a.q.action then (acceptedEvents c).length + (publishEvents c).length +
    (copyJobEvents c).length else (skippedEvents c).length) +
  (unlinkEvents c).length + (choice c).length +
  (if retained c.a.q then (retainEvents c).length else (releaseJobEvents c).length) +
  (restore c).length

def Bounded (p : Mapping) (c : Call) (xs : DropTrace) (plan : Plan) (d : Checkpoints) :=
  localSteps c ≤ 75 ∧ GossipPeerDown.RISCV64.Bounded c.gossip xs plan ∧
  (ShellEvent.RISCV64.publicTrace (c.base-79920) c.a.actions c.work c.a.q.action).length ≤ 59 ∧
  (ShellEvent.Fits c.a.q.action →
    (Copy.RISCV64.callTrace (Copy.RISCV64.readCopyJob p d.job c.work) c.a.source c.a.target).length ≤ 38 + 8 * c.a.q.id.length) ∧
  (¬retained c.a.q →
    (PeerRelease.RISCV64.publicTrace (c.base-57904) c.work c.a.child.cell c.a.peer c.a.q.release).length ≤ 6 * c.a.q.release.count + 7)

def Results (post : Mapping → Call → Machine → DropTrace → Plan → Checkpoints → Machine → Prop) :=
  ∀ p c s, Boundary c p s → ∃ xs plan d u, Execution p c s xs plan d u ∧ post p c s xs plan d u

def PublicTraceClaim : Prop := ∀ p q c s t, Boundary c p s → Boundary c q t →
  ∃ xs plan d f u v, Execution p c s xs plan d u ∧ Execution q c t xs plan f v ∧
    ShellEvent.RISCV64.publicTrace (c.base-79920) c.a.actions c.work c.a.q.action = ShellEvent.RISCV64.publicTrace (c.base-79920) c.a.actions c.work c.a.q.action ∧
    (ShellEvent.Fits c.a.q.action → Copy.RISCV64.callTrace (Copy.RISCV64.readCopyJob p d.job c.work) c.a.source c.a.target = Copy.RISCV64.callTrace (Copy.RISCV64.readCopyJob q f.job c.work) c.a.source c.a.target ∧
      Copy.RISCV64.callAccess (Copy.RISCV64.readCopyJob p d.job c.work) c.work c.a.source c.a.target = Copy.RISCV64.callAccess (Copy.RISCV64.readCopyJob q f.job c.work) c.work c.a.source c.a.target) ∧
    (¬retained c.a.q → PeerRelease.RISCV64.publicTrace (c.base-57904) c.work c.a.child.cell c.a.peer c.a.q.release = PeerRelease.RISCV64.publicTrace (c.base-57904) c.work c.a.child.cell c.a.peer c.a.q.release)

def ReferenceClaim : Prop := Results (fun p c s _ _ d u => Value p c s d u)
def ABIClaim : Prop := Results (fun p c s _ _ _ u => ABI c p s u)
def MemoryClaim : Prop := Results (fun p c s _ plan d u =>
  Unchanged c p s u ∧ Nested p c plan d)
def TerminationClaim : Prop := Results (fun p c s xs plan d u =>
  Bounded p c xs plan d ∧ ∀ ys other f v, Execution p c s ys other f v → v = u)
def DisclosureClaim : Prop := Results (fun p c s _ _ d u =>
  Value p c s d u ∧ Unchanged c p s u)
def EffectsClaim : Prop := Results (fun p c s _ _ d u =>
  ABI c p s u ∧ Value p c s d u)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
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
    GossipPeerDown.RISCV64.requirements.timing ∧ ActionReserve.RISCV64.requirements.timing ∧
    Copy.RISCV64.requirements.timing ∧ PeerRelease.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim


end Libp2p.PeerDown.RISCV64
