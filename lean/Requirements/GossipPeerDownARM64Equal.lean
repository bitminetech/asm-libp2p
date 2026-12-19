import Models.GossipPeerDownARM64Scan
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


abbrev DropTrace := List PromiseDropPeer.ARM64.Observation

def Execution (c : Call) (s : State) (xs : DropTrace) (plan : Plan) (u : State) :=
  ∃ a b, Segment c.base s (lead c) a ∧
    PromiseDropPeer.ARM64.Run (c.base-4176) a c.a.q.promiseOffset b ∧
    PromiseDropPeer.ARM64.events (c.base-4176) a c.a.q.promiseOffset = xs ∧
    Scan c plan c.a.cell c.a.topic c.a.q.rows b u

def rowSteps (c : Call) (plan : Plan) (cell topic : Word) (row : Row) :=
  let tr := plan cell topic row

  (testCount c ++ testUsed c topic).length + (advance c).length +
  if active row then (testJoined c cell).length + (countEvents c cell topic).length +
    (if released row then (release c topic).length else 0) +
    (if joined row then (prepareLeave c).length + (reload c).length + (tr.length) else 0)
  else 0

def scanSteps (c : Call) (plan : Plan) : Word → Word → List Row → Nat
  | _, _, [] => (testCount c ++ restore c).length
  | cell, topic, row :: rest =>
    rowSteps c plan cell topic row + scanSteps c plan (cell+64) (topic+456) rest

def Bounded (c : Call) (xs : DropTrace) (plan : Plan) :=
  (lead c).length + xs.length + scanSteps c plan c.a.cell c.a.topic c.a.q.rows ≤
    8 * PromiseDropPeer.capacity + 32 + 75 * c.a.q.rows.length

def Value (c : Call) (s u : State) :=
  ptr u = 0 ∧ agrees c.a (peek u.mem) (finalView .arm64 c.a (peek s.mem)) ∧
    u.fpsr = c.a.q.rows.foldl rowFlags (s.fpsr)

def Results (post : Call → State → DropTrace → Plan → State → Prop) :=
  ∀ c s, Boundary c s → ∃ xs plan u, Execution c s xs plan u ∧ post c s xs plan u

def PublicTraceClaim : Prop := ∀ c s t, Boundary c s → Boundary c t →
  ∃ xs plan u v, Execution c s xs plan u ∧ Execution c t xs plan v

def ReferenceClaim : Prop := Results (fun c s _ _ u => Value c s u)
def ABIClaim : Prop := Results (fun _ s _ _ u => ScoreMeshLeave.ARM64.ABI s u)
def MemoryClaim : Prop := Results (fun c s _ plan u =>
  Same c s u.mem ∧ NestedAll c plan c.a.cell c.a.topic c.a.q.rows)
def TerminationClaim : Prop := Results (fun c s xs plan u =>
  Bounded c xs plan ∧ ∀ ys other v, Execution c s ys other v → v = u)
def DisclosureClaim : Prop := Results (fun c s _ _ u =>
  Value c s u ∧ Same c s u.mem)
def EffectsClaim : Prop := Results (fun c s _ _ u =>
  ScoreMeshLeave.ARM64.ABI s u ∧ Value c s u)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .bitfield .W64 .UBFM _ _ _ _
  | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 _ _ _ | .b _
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
    PromiseDropPeer.ARM64.requirements.timing ∧ MeshRemove.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GossipPeerDown.ARM64
