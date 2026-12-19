import Models.GossipPeerDownRISCV64Scan
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)


abbrev DropTrace := List QEvent.RISCV64.Observation

def Execution (p : Mapping) (c : Call) (s : Machine) (xs : DropTrace) (plan : Plan) (u : Machine) :=
  ∃ a b, Segment c.base c.caller s (lead c) a ∧
    PromiseDropPeer.RISCV64.Run (c.forget p s) a b ∧
    PromiseDropPeer.RISCV64.fullTrace (c.forget p s) = xs ∧
    Scan p c plan c.a.cell c.a.topic c.a.q.rows b u

def rowSteps (c : Call) (plan : Plan) (cell topic : Word) (row : Row) :=
  let tr := plan cell topic row
  let k := c.child cell topic row
  (testCount c ++ testUsed c topic).length + (advance c).length +
  if active row then (testJoined c cell).length + (countEvents c cell topic).length +
    (if released row then (release c topic).length else 0) +
    (if joined row then (prepareLeave c).length + (reload c).length + ((MeshRemove.RISCV64.lead k).length + tr.pre.length + tr.body.length + tr.post.length +
    (MeshRemove.RISCV64.tailTrace k).length) else 0)
  else 0

def scanSteps (c : Call) (plan : Plan) : Word → Word → List Row → Nat
  | _, _, [] => (testCount c ++ restore c).length
  | cell, topic, row :: rest =>
    rowSteps c plan cell topic row + scanSteps c plan (cell+64) (topic+456) rest

def Bounded (c : Call) (xs : DropTrace) (plan : Plan) :=
  (lead c).length + xs.length + scanSteps c plan c.a.cell c.a.topic c.a.q.rows ≤
    8 * PromiseDropPeer.capacity + 32 + 1046 * c.a.q.rows.length

def Safe (c : Call) (xs : List Observation) :=
  ∀ o ∈ xs, ∀ a n, o.data = some (a,n) → c.readable a n

def Traffic (c : Call) :=
  Safe c (lead c ++ testCount c ++ advance c ++ restore c) ∧
  ∀ cell topic row, c.a.atRow cell topic row →
    Safe c (testUsed c topic ++ testJoined c cell ++ prepareLeave c ++ reload c ++
      countEvents c cell topic ++ release c topic)

def Value (p : Mapping) (c : Call) (s u : Machine) :=
  u.regs.get? .x10 = some 0 ∧ agrees c.a (loadWord p u) (finalView .riscv64 c.a (loadWord p s)) ∧
    controls u = c.a.q.rows.foldl rowFlags (controls s)

def Results (post : Mapping → Call → Machine → DropTrace → Plan → Machine → Prop) :=
  ∀ p c s, Boundary c p s → ∃ xs plan u, Execution p c s xs plan u ∧ post p c s xs plan u

def PublicTraceClaim : Prop := ∀ p q c s t, Boundary c p s → Boundary c q t →
  ∃ xs plan u v, Execution p c s xs plan u ∧ Execution q c t xs plan v

def ReferenceClaim : Prop := Results (fun p c s _ _ u => Value p c s u)
def ABIClaim : Prop := Results (fun p c s _ _ u => ABI c p s u)
def MemoryClaim : Prop := Results (fun p c s _ plan u =>
  Unchanged c p s u ∧ Traffic c ∧ NestedAll c plan c.a.cell c.a.topic c.a.q.rows)
def TerminationClaim : Prop := Results (fun p c s xs plan u =>
  Bounded c xs plan ∧ ∀ ys other v, Execution p c s ys other v → v = u)
def DisclosureClaim : Prop := Results (fun p c s _ _ u =>
  Value p c s u ∧ Unchanged c p s u)
def EffectsClaim : Prop := Results (fun p c s _ _ u =>
  ABI c p s u ∧ Value p c s u)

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
    PromiseDropPeer.RISCV64.requirements.timing ∧ MeshRemove.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GossipPeerDown.RISCV64
