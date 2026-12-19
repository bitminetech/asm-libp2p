import Requirements.PeerDownX86_64Publication
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


abbrev DropTrace := GossipPeerDown.X86_64.DropTrace
abbrev Plan := GossipPeerDown.X86_64.Plan

structure Checkpoints where
  gossipIn : Cpu
  gossipOut : Cpu
  reserveIn : Cpu
  reservedOut : Cpu
  publishIn : Cpu
  published : Cpu
  job : Cpu
  notifyOut : Cpu
  detached : Cpu
  decided : Cpu
  releaseIn : Cpu
  closed : Cpu

def Execution (rights : Rights) (c : Call) (s : Cpu) (xs : DropTrace) (plan : Plan)
    (d : Checkpoints) (u : Cpu) :=
  Segment rights c.base s (lead c) d.gossipIn ∧
  GossipPeerDown.X86_64.Execution rights c.gossip d.gossipIn xs plan d.gossipOut ∧
  PublishRun rights c d.gossipOut d.reserveIn d.reservedOut d.publishIn d.published d.job d.notifyOut ∧
  CloseRun rights c d.notifyOut d.detached d.decided d.releaseIn d.closed u

def entrySpill0 (c : Call) (s : Cpu) := poke s.mem (c.frame+48) (c.a.state)
def entrySpill1 (c : Call) (s : Cpu) := poke (entrySpill0 c s) (c.frame+56) (c.a.request)
def entrySpill2 (c : Call) (s : Cpu) := poke (entrySpill1 c s) (c.frame+64) (c.a.actions)
def entrySpill3 (c : Call) (s : Cpu) := poke (entrySpill2 c s) (c.frame+72) (c.a.peer)
def entrySpill4 (c : Call) (s : Cpu) := poke (entrySpill3 c s) (c.frame-8) (c.base+36)

def Value (c : Call) (s : Cpu) (d : Checkpoints) (u : Cpu) :=
  d.gossipIn.mem = entrySpill4 c s ∧ d.gossipIn.mxcsr = s.mxcsr ∧
  GossipPeerDown.X86_64.Value c.gossip d.gossipIn d.gossipOut ∧
  PublishValue c d.gossipOut d.reserveIn d.reservedOut d.publishIn d.published d.job d.notifyOut ∧
  CloseValue c d.notifyOut d.detached d.decided d.releaseIn u

def Nested (rights : Rights) (c : Call) (plan : Plan) (d : Checkpoints) :=
  GossipPeerDown.X86_64.Boundary rights c.gossip d.gossipIn ∧
  GossipPeerDown.X86_64.NestedAll c.gossip plan c.a.child.cell c.a.child.topic c.a.q.departure.rows ∧
  PublishEntry rights c d.reserveIn d.job ∧
  CloseEntry rights c d.releaseIn

def localSteps (c : Call) :=
  (lead c).length + (prepareActionEvents c).length +
  (if ShellEvent.Fits c.a.q.action then (acceptedEvents c).length + (publishEvents c).length +
    (copyJobEvents c).length else (skippedEvents c).length) +
  (unlinkEvents c).length + (choice c).length +
  (if retained c.a.q then (retainEvents c).length else (releaseJobEvents c).length) +
  (restore c).length

def Bounded (c : Call) (xs : DropTrace) (plan : Plan) (d : Checkpoints) :=
  localSteps c ≤ 69 ∧ GossipPeerDown.X86_64.Bounded c.gossip xs plan ∧
  (ActionReserve.X86_64.events (c.base-92816) d.reserveIn c.a.q.action).length ≤ 59 ∧
  (ShellEvent.Fits c.a.q.action →
    (Copy.X86_64.Trace d.job).length ≤ 38 + 8 * c.a.q.id.length) ∧
  (¬retained c.a.q →
    (PeerRelease.X86_64.events (c.base-61152) d.releaseIn c.a.q.release).length ≤ 6 * c.a.q.release.count + 7)

def Results (post : Rights → Call → Cpu → DropTrace → Plan → Checkpoints → Cpu → Prop) :=
  ∀ rights c s, Boundary rights c s → ∃ xs plan d u, Execution rights c s xs plan d u ∧ post rights c s xs plan d u

def PublicTraceClaim : Prop := ∀ rights c s t, Boundary rights c s → Boundary rights c t →
  ∃ xs plan d f u v, Execution rights c s xs plan d u ∧ Execution rights c t xs plan f v ∧
    ActionReserve.X86_64.events (c.base-92816) d.reserveIn c.a.q.action = ActionReserve.X86_64.events (c.base-92816) f.reserveIn c.a.q.action ∧
    (ShellEvent.Fits c.a.q.action → Copy.X86_64.Trace d.job = Copy.X86_64.Trace f.job) ∧
    (¬retained c.a.q → PeerRelease.X86_64.events (c.base-61152) d.releaseIn c.a.q.release = PeerRelease.X86_64.events (c.base-61152) f.releaseIn c.a.q.release)

def ReferenceClaim : Prop := Results (fun _ c s _ _ d u => Value c s d u)
def ABIClaim : Prop := Results (fun _ _ s _ _ _ u => ScoreMeshLeave.X86_64.ABI s u)
def MemoryClaim : Prop := Results (fun rights c s _ plan d u =>
  Same c s u.mem ∧ Nested rights c plan d)
def TerminationClaim : Prop := Results (fun rights c s xs plan d u =>
  Bounded c xs plan d ∧ ∀ ys other f v, Execution rights c s ys other f v → v = u)
def DisclosureClaim : Prop := Results (fun _ c s _ _ d u =>
  Value c s d u ∧ Same c s u.mem)
def EffectsClaim : Prop := Results (fun _ c s _ _ d u =>
  ScoreMeshLeave.X86_64.ABI s u ∧ Value c s d u)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .lea .q _ _ | .bin .test .q _ _ | .bin .or .q _ _ | .bin .xor .d _ _
  | .shift .shl .q _ (.imm8 _) | .shift .shr .q _ (.imm8 _) | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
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
    GossipPeerDown.X86_64.requirements.timing ∧ ActionReserve.X86_64.requirements.timing ∧
    Copy.X86_64.requirements.timing ∧ PeerRelease.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim


end Libp2p.PeerDown.X86_64
