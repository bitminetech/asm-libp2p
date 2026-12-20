import Requirements.RpcMsgRISCV64Pairs
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



/-- One unit per stage in addition to its local instructions. Each child
    has a separate bound in the same order as the execution report. -/
def localCost : List Stage → Nat
  | [] => 0
  | .code ev :: ks => ev.length + 1 + localCost ks
  | _ :: ks => 1 + localCost ks

def Within (c : Call) (es : List Observation) (x : Record) : Stage → Prop
  | .code _ => True
  | .parsePacket => es.length ≤ 615*(c.a.q.bytes.length+1)
  | .digest f => (Hash.RISCV64.trace (c.hashInput (topic c.a.q f))).length ≤ 16 + 8*(topic c.a.q f).length
  | .find f => (TopicFind.RISCV64.publicTrace c.find c.a.state (c.frame+192) (c.frame+464) (query c.a.q f)).length ≤ (10 * (query c.a.q f).count + 14) * (query c.a.q f).entries.length + 16
  | .alloc f => (HeapAlloc.RISCV64.events (c.allocation f)).length ≤ 2600

  | .penalty i => ∀ p l, InvalidRun c p i x.1 x.2 l →
      (ScoreInvalid.RISCV64.visits (c.penalty i)).length + l.length ≤ 641

def Limits (c : Call) (es : List Observation) : List Stage → Report → Prop
  | [], [] => True
  | k :: ks, x :: xs => Within c es x k ∧ Limits c es ks xs
  | _, _ => False

def Bounded (c : Call) (es : List Observation) (tr : Report) :=
  localCost (route c) ≤ 1024 + 30*c.a.q.bytes.length + 11*c.a.q.heads.length ∧ Limits c es (route c) tr

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Entry c p s → ∃ es tr u, Execution c p s es tr u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p s u => Value c p s u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PbNext.RISCV64.requirements ∧
    Discv5.Baseline.Equal Hash.RISCV64.requirements ∧
    Discv5.Baseline.Equal TopicFind.RISCV64.requirements ∧
    Discv5.Baseline.Equal HeapAlloc.RISCV64.requirements ∧
    Discv5.Baseline.Equal ScoreInvalid.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  PbNext.RISCV64.requirements.termination ∧
    Hash.RISCV64.requirements.termination ∧
    TopicFind.RISCV64.requirements.termination ∧
    HeapAlloc.RISCV64.requirements.termination ∧
    ScoreInvalid.RISCV64.requirements.termination ∧
  ∀ c p s, Entry c p s → ∃ es tr u, Execution c p s es tr u ∧ Bounded c es tr ∧
    ∀ fs other v, Execution c p s fs other v → v = u
def DisclosureClaim : Prop := Results (fun c p s u => Value c p s u ∧ Same c p s u) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (i : instruction) : Bool :=
  match i with
  | .UTYPE (_,_,.LUI) | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
  | .MUL (_,_,_,⟨.Low,.Signed,.Signed⟩) | .LOAD (_,_,_,true,1)
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,1) | .STORE (_,_,_,8) => true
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
    PbNext.RISCV64.requirements.timing ∧
    Hash.RISCV64.requirements.timing ∧
    TopicFind.RISCV64.requirements.timing ∧
    HeapAlloc.RISCV64.requirements.timing ∧
    ScoreInvalid.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.RpcMsg.RISCV64
