import Requirements.MplexFrameARM64Pairs

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



/-- One unit per stage in addition to its local instructions. Each child
    has a separate bound in the same order as the execution report. -/
def localCost : List Stage → Nat
  | [] => 0
  | .code ev :: ks => ev.length + 1 + localCost ks
  | _ :: ks => 1 + localCost ks

def Within (c : Call) (x : Record) : Stage → Prop
  | .code _ => x.2.2 = none
  | .find => (MuxFind.ARM64.events c.find x.1 (query c.a.q)).length ≤ 13 * c.a.q.chain.length + 12
  | .create => StreamNew.ARM64.cost c.create x.1 c.a.q.stream ≤ 1350 + 11*c.a.q.stream.table.heads.length
  | .resolve => (StreamIndex.ARM64.callTrace c.slotIndex x.1).length ≤ 13
  | .reset => (MuxRst.ARM64.callTrace c.reset x.1 c.a.q.resets).length ≤ 12
  | .closeFrame => ∃ records, MuxEndFrame.ARM64.Traced c.finishFrame x.1 x.2.1 c.a.q.finish records ∧
    (MuxEndFrame.ARM64.entry c.finishFrame x.1 c.a.q.finish).length + records.cost +
      (MuxEndFrame.ARM64.resume c.finishFrame c.a.q.finish).length + (MuxEndFrame.ARM64.exitPath c.finishFrame x.1).length ≤ 2100 + 942*c.a.q.finish.kill.reset.nodes.length
  | .fail => ∃ tr, x.2.2 = some tr ∧ MuxError.ARM64.Bounded (c.inner c.a.q.error) tr

def Limits (c : Call) : List Stage → Report → Prop
  | [], [] => True
  | k :: ks, x :: xs => Within c x k ∧ Limits c ks xs
  | _, _ => False

def Bounded (c : Call) (tr : Report) :=
  localCost (route c) ≤ 224 ∧ Limits c (route c) tr

def Results (post : Call → State → State → Prop) : Prop :=
  ∀ c s, Entry c s → ∃ tr u, Execution c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal MuxFind.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamNew.ARM64.requirements ∧
    Discv5.Baseline.Equal MuxRst.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamIndex.ARM64.requirements ∧
    Discv5.Baseline.Equal MuxEndFrame.ARM64.requirements ∧
    Discv5.Baseline.Equal MuxError.ARM64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  MuxFind.ARM64.requirements.termination ∧
    StreamNew.ARM64.requirements.termination ∧
    MuxRst.ARM64.requirements.termination ∧
    StreamIndex.ARM64.requirements.termination ∧
    MuxEndFrame.ARM64.requirements.termination ∧
    MuxError.ARM64.requirements.termination ∧
  ∀ c s, Entry c s → ∃ tr u, Execution c s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution c s other v → v = u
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
    MuxFind.ARM64.requirements.timing ∧
    StreamNew.ARM64.requirements.timing ∧
    MuxRst.ARM64.requirements.timing ∧
    StreamIndex.ARM64.requirements.timing ∧
    MuxEndFrame.ARM64.requirements.timing ∧
    MuxError.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MplexFrame.ARM64
