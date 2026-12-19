import Requirements.OnUnsubscribeX86_64Execution

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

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

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PruneTo.X86_64.requirements ∧
  Discv5.Baseline.Equal GSAnnounce.X86_64.requirements ∧
  Discv5.Baseline.Equal MeshRemove.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution rights c s other v → v = u
def PublicTraceClaim : Prop :=
  ∀ rights c s t, Entry rights c s → Entry rights c t → SamePublic c s t →
    ∃ tr u v, Execution rights c s tr u ∧ Execution rights c t tr v
def DisclosureClaim : Prop := Results (fun c s u => Value c s u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .bin .or .q _ _ | .shift .shl .q _ (.imm8 6)
  | .lea .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
  | .movx .zero .d .b _ _ | .jcc .b _ | .imulr .q _ _ _ | .jcc .ae _ | .bin .cmp .q _ _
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
    PruneTo.X86_64.requirements.timing ∧ GSAnnounce.X86_64.requirements.timing ∧ MeshRemove.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnUnsubscribe.X86_64
