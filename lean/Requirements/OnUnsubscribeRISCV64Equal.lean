import Requirements.OnUnsubscribeRISCV64Execution
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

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

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p s u => Value c p s u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PruneTo.RISCV64.requirements ∧
  Discv5.Baseline.Equal GSAnnounce.RISCV64.requirements ∧
  Discv5.Baseline.Equal MeshRemove.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution c p s other v → v = u
def PublicTraceClaim : Prop :=
  ∀ c p q s t, Entry c p s → Entry c q t → SamePublic c p q s t →
    ∃ tr u v, Execution c p s tr u ∧ Execution c q t tr v
def DisclosureClaim : Prop := Results (fun c p s u => Value c p s u ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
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
    PruneTo.RISCV64.requirements.timing ∧ GSAnnounce.RISCV64.requirements.timing ∧ MeshRemove.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnUnsubscribe.RISCV64
