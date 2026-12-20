import Requirements.RpcMsgX86_64Pairs
import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



/-- One unit per stage in addition to its local instructions. Each child
    has a separate bound in the same order as the execution report. -/
def localCost : List Stage → Nat
  | [] => 0
  | .code ev :: ks => ev.length + 1 + localCost ks
  | _ :: ks => 1 + localCost ks

def Within (c : Call) (es : List Observation) (x : Record) : Stage → Prop
  | .code _ => True
  | .parsePacket => es.length ≤ 615*(c.a.q.bytes.length+1)
  | .digest f => (Hash.X86_64.callTrace c.digest x.1 (topic c.a.q f)).length ≤ 16 + 8*(topic c.a.q f).length
  | .find f => (TopicFind.X86_64.events c.find x.1 (query c.a.q f)).length ≤ (10 * (query c.a.q f).count + 14) * (query c.a.q f).entries.length + 16
  | .alloc f => (HeapAlloc.X86_64.events c.alloc x.1 (messageHeap c.a.q f)).length ≤ 2600

  | .penalty i => ∀ rights l, InvalidRun rights c i x.1 x.2 l →
      l.1.length + l.2.length ≤ 40

def Limits (c : Call) (es : List Observation) : List Stage → Report → Prop
  | [], [] => True
  | k :: ks, x :: xs => Within c es x k ∧ Limits c es ks xs
  | _, _ => False

def Bounded (c : Call) (es : List Observation) (tr : Report) :=
  localCost (route c) ≤ 1024 + 30*c.a.q.bytes.length + 11*c.a.q.heads.length ∧ Limits c es (route c) tr

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Entry rights c s → ∃ es tr u, Execution rights c s es tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PbNext.X86_64.requirements ∧
    Discv5.Baseline.Equal Hash.X86_64.requirements ∧
    Discv5.Baseline.Equal TopicFind.X86_64.requirements ∧
    Discv5.Baseline.Equal HeapAlloc.X86_64.requirements ∧
    Discv5.Baseline.Equal ScoreInvalid.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  PbNext.X86_64.requirements.termination ∧
    Hash.X86_64.requirements.termination ∧
    TopicFind.X86_64.requirements.termination ∧
    HeapAlloc.X86_64.requirements.termination ∧
    ScoreInvalid.X86_64.requirements.termination ∧
  ∀ rights c s, Entry rights c s → ∃ es tr u, Execution rights c s es tr u ∧ Bounded c es tr ∧
    ∀ fs other v, Execution rights c s fs other v → v = u
def DisclosureClaim : Prop := Results (fun c s u => Value c s u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .bin .or .q _ _ | .shift .shl .q _ (.imm8 6)
  | .lea .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
  | .movx .zero .q .b _ _ | .mov .b _ _ | .jcc .b _ | .imulr .q _ _ _ | .jcc .ae _ | .bin .cmp .q _ _
  | .shift .shl .q _ (.imm8 32) | .shift .shr .q _ (.imm8 32) | .shift .shr .q _ (.imm8 3) | .shift .shr .q _ (.imm8 2)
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
    PbNext.X86_64.requirements.timing ∧
    Hash.X86_64.requirements.timing ∧
    TopicFind.X86_64.requirements.timing ∧
    HeapAlloc.X86_64.requirements.timing ∧
    ScoreInvalid.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.RpcMsg.X86_64
