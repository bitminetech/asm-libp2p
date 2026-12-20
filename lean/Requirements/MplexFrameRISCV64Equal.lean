import Requirements.MplexFrameRISCV64Pairs
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



/-- One unit per stage in addition to its local instructions. Each child
    has a separate bound in the same order as the execution report. -/
def localCost : List Stage → Nat
  | [] => 0
  | .code ev :: ks => ev.length + 1 + localCost ks
  | _ :: ks => 1 + localCost ks

def Within (c : Call) (x : Record) : Stage → Prop
  | .code _ => x.2.2 = none
  | .find => (MuxFind.RISCV64.publicTrace c.find c.a.state (c.frame+64) (c.frame+88) (query c.a.q)).length ≤ 11 * c.a.q.chain.length + 11
  | .create => StreamNew.RISCV64.cost (c.allocate c.a.q.stream) ≤ 1350 + 11*c.a.q.stream.table.heads.length
  | .resolve => (StreamIndex.RISCV64.trace c.resolve).length ≤ 13
  | .reset => (MuxRst.RISCV64.trace (c.enqueue c.a.q.resets (c.a.q.header+5))).length ≤ 12
  | .closeFrame => MuxEndFrame.RISCV64.cost (c.endChild c.a.q.finish) ≤ 2100 + 942*c.a.q.finish.kill.reset.nodes.length
  | .fail => ∃ tr, x.2.2 = some tr ∧ MuxError.RISCV64.Bounded (c.inner c.a.q.error) tr

def Limits (c : Call) : List Stage → Report → Prop
  | [], [] => True
  | k :: ks, x :: xs => Within c x k ∧ Limits c ks xs
  | _, _ => False

def Bounded (c : Call) (tr : Report) :=
  localCost (route c) ≤ 224 ∧ Limits c (route c) tr

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p s u => Value c p s u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal MuxFind.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamNew.RISCV64.requirements ∧
    Discv5.Baseline.Equal MuxRst.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamIndex.RISCV64.requirements ∧
    Discv5.Baseline.Equal MuxEndFrame.RISCV64.requirements ∧
    Discv5.Baseline.Equal MuxError.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  MuxFind.RISCV64.requirements.termination ∧
    StreamNew.RISCV64.requirements.termination ∧
    MuxRst.RISCV64.requirements.termination ∧
    StreamIndex.RISCV64.requirements.termination ∧
    MuxEndFrame.RISCV64.requirements.termination ∧
    MuxError.RISCV64.requirements.termination ∧
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ Bounded c tr ∧
    ∀ other v, Execution c p s other v → v = u
def DisclosureClaim : Prop := Results (fun c p s u => Value c p s u ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (i : instruction) : Bool :=
  match i with
  | .UTYPE (_,_,.LUI) | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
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
    MuxFind.RISCV64.requirements.timing ∧
    StreamNew.RISCV64.requirements.timing ∧
    MuxRst.RISCV64.requirements.timing ∧
    StreamIndex.RISCV64.requirements.timing ∧
    MuxEndFrame.RISCV64.requirements.timing ∧
    MuxError.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MplexFrame.RISCV64
