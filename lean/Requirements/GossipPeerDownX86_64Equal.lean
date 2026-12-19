import Models.GossipPeerDownX86_64Scan
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


abbrev DropTrace := List Observation

def Execution (rights : Rights) (c : Call) (s : Cpu) (xs : DropTrace) (plan : Plan) (u : Cpu) :=
  ∃ a b, Segment rights c.base s (lead c) a ∧
    PromiseDropPeer.X86_64.Run (dropRights rights) (c.base-4112) a c.a.q.promiseOffset b ∧
    PromiseDropPeer.X86_64.events (c.base-4112) a c.a.q.promiseOffset = xs ∧
    Scan rights c plan c.a.cell c.a.topic c.a.q.rows b u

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
    8 * PromiseDropPeer.capacity + 32 + 85 * c.a.q.rows.length

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧ agrees c.a (peek u.mem) (finalView .x86_64 c.a (peek s.mem)) ∧
    u.mxcsr = c.a.q.rows.foldl rowFlags (s.mxcsr)

def Results (post : Rights → Call → Cpu → DropTrace → Plan → Cpu → Prop) :=
  ∀ rights c s, Boundary rights c s → ∃ xs plan u, Execution rights c s xs plan u ∧ post rights c s xs plan u

def PublicTraceClaim : Prop := ∀ rights c s t, Boundary rights c s → Boundary rights c t →
  ∃ xs plan u v, Execution rights c s xs plan u ∧ Execution rights c t xs plan v

def ReferenceClaim : Prop := Results (fun _ c s _ _ u => Value c s u)
def ABIClaim : Prop := Results (fun _ _ s _ _ u => ScoreMeshLeave.X86_64.ABI s u)
def MemoryClaim : Prop := Results (fun _ c s _ plan u =>
  Same c s u.mem ∧ NestedAll c plan c.a.cell c.a.topic c.a.q.rows)
def TerminationClaim : Prop := Results (fun rights c s xs plan u =>
  Bounded c xs plan ∧ ∀ ys other v, Execution rights c s ys other v → v = u)
def DisclosureClaim : Prop := Results (fun _ c s _ _ u =>
  Value c s u ∧ Same c s u.mem)
def EffectsClaim : Prop := Results (fun _ c s _ _ u =>
  ScoreMeshLeave.X86_64.ABI s u ∧ Value c s u)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .lea .q _ _ | .bin .test .q _ _ | .bin .or .q _ _ | .bin .xor .d _ _
  | .shift .shr .q _ (.imm8 _) | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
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
    PromiseDropPeer.X86_64.requirements.timing ∧ MeshRemove.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GossipPeerDown.X86_64
