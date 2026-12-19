import Requirements.OnUnsubscribeARM64Execution

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def rowCost (c : Call) (i j : Nat) (tr : RowTrace) :=
  (moreEvents c ++ memberEvents c i j).length + (nextEvents c).length +
  match tr with
  | none => 0
  | some (xs,ys) => (pruneEvents c).length + xs.length + (leaveEvents c).length +
      leaveCost c i j ys + (recoverEvents c).length

def peerCost (c : Call) (i : Nat) : Nat → List RowTrace → Nat
  | _, [] => (moreEvents c).length
  | j, h::tail => rowCost c i j h + peerCost c i (j+1) tail

def endCost (c : Call) (tr : Report) :=
  match OnUnsubscribe.target c.a.q with
  | none => 0
  | some i => (selectEvents c i).length +
      match tr with
      | none => 0
      | some (xs,ys,b) => (prepareEvents c i).length + peerCost c i 0 xs +
          (sendEvents c).length + ys.length + (finalEvents c i b).length

def Bounded (c : Call) (tr : Report) :=
  (leadEvents c).length + (lookupEvents c).length + endCost c tr + (restoreEvents c).length ≤
    110 + 2400*c.a.q.count + 15200*c.a.q.peers

def Results (post : Call → State → State → Prop) : Prop :=
  ∀ c s, Entry c s → ∃ tr u, Execution c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PruneTo.ARM64.requirements ∧
  Discv5.Baseline.Equal GSAnnounce.ARM64.requirements ∧
  Discv5.Baseline.Equal MeshRemove.ARM64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  ∀ c s, Entry c s → ∃ tr u, Execution c s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution c s other v → v = u
def PublicTraceClaim : Prop :=
  ∀ c s t, Entry c s → Entry c t → SamePublic c s t →
    ∃ tr u v, Execution c s tr u ∧ Execution c t tr v
def DisclosureClaim : Prop := Results (fun c s u => Value c s u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .bitfield .W64 .UBFM _ _ _ _
  | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 _ _ _ | .b _
  | .ldr .W32 .B8 false _ _ | .addSubImm .W64 .SUBS _ _ _ false
  | .bCond .EQ _ | .bCond .NE _ | .bCond .CC _ | .bCond .CS _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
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
    PruneTo.ARM64.requirements.timing ∧ GSAnnounce.ARM64.requirements.timing ∧ MeshRemove.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnUnsubscribe.ARM64
