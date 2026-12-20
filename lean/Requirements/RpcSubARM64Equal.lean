import Requirements.RpcSubARM64Pairs
import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



/-- One unit per stage in addition to its local instructions. Each child
    has a separate bound in the same order as the execution report. -/
def localCost : List Stage → Nat
  | [] => 0
  | .code ev :: ks => ev.length + 1 + localCost ks
  | _ :: ks => 1 + localCost ks

def Within (c : Call) (es : List Observation) (x : Record) : Stage → Prop
  | .code _ => True
  | .parsePacket => es.length ≤ 615*(c.a.q.bytes.length+1)
  | .digest f => (Hash.ARM64.callTrace c.digest x.1 (topic c.a.q f)).length ≤ 16 + 8*(topic c.a.q f).length
  | .find f => (TopicFind.ARM64.events c.find x.1 (query c.a.q f)).length ≤ (10 * (query c.a.q f).count + 14) * (query c.a.q f).entries.length + 16
  | .notify f => (PeerTopic.ARM64.events c.notify x.1 (notification c.a.q f)).length ≤ 40 + 7*(notification c.a.q f).n

  | .remove i => ∀ l, LeaveRun c i x.1 x.2 l → leaveCost c i l ≤ 1006

def Limits (c : Call) (es : List Observation) : List Stage → Report → Prop
  | [], [] => True
  | k :: ks, x :: xs => Within c es x k ∧ Limits c es ks xs
  | _, _ => False

def Bounded (c : Call) (es : List Observation) (tr : Report) :=
  localCost (route c) ≤ 1024 + 20*c.a.q.bytes.length + 10*c.a.q.entries.length ∧ Limits c es (route c) tr

def Results (post : Call → State → State → Prop) : Prop :=
  ∀ c s, Entry c s → ∃ es tr u, Execution c s es tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PbNext.ARM64.requirements ∧
    Discv5.Baseline.Equal Hash.ARM64.requirements ∧
    Discv5.Baseline.Equal TopicFind.ARM64.requirements ∧
    Discv5.Baseline.Equal PeerTopic.ARM64.requirements ∧
    Discv5.Baseline.Equal MeshRemove.ARM64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  PbNext.ARM64.requirements.termination ∧
    Hash.ARM64.requirements.termination ∧
    TopicFind.ARM64.requirements.termination ∧
    PeerTopic.ARM64.requirements.termination ∧
    MeshRemove.ARM64.requirements.termination ∧
  ∀ c s, Entry c s → ∃ es tr u, Execution c s es tr u ∧ Bounded c es tr ∧
    ∀ fs other v, Execution c s fs other v → v = u
def DisclosureClaim : Prop := Results (fun c s u => Value c s u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .B8 _ _ | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .bitfield .W64 .UBFM _ _ _ _
  | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 _ _ _ | .b _
  | .ldr .W32 .B8 false _ _ | .addSubImm .W64 .SUBS _ _ _ false
  | .bCond .EQ _ | .bCond .NE _ | .bCond .CC _ | .bCond .CS _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
  | .addSubImm .W64 .ADDS _ _ _ false | .moveWide .W64 .MOVK _ _ _
  | .logicalImm .W64 .ORR _ _ _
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
    PbNext.ARM64.requirements.timing ∧
    Hash.ARM64.requirements.timing ∧
    TopicFind.ARM64.requirements.timing ∧
    PeerTopic.ARM64.requirements.timing ∧
    MeshRemove.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.RpcSub.ARM64
