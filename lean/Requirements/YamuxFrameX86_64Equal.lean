import Requirements.YamuxFrameX86_64Pairs
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)



/-- One unit per stage in addition to its local instructions. Each child
    has a separate bound in the same order as the execution report. -/
def localCost : List Stage → Nat
  | [] => 0
  | .code ev :: ks => ev.length + 1 + localCost ks
  | _ :: ks => 1 + localCost ks

def Within (rights : Rights) (c : Call) (x : Record) : Stage → Prop
  | .code _ => x.2.2 = none
  | .choose => ∃ records, YamuxStream.X86_64.Observed rights c.choose x.1 c.a.q.stream x.1 x.2.1 (YamuxStream.X86_64.route c.a.q.stream) records ∧
    (records.map YamuxStream.X86_64.Record.cost).sum ≤ 1450 + 26*c.a.q.stream.chain.length + 11*c.a.q.stream.stream.table.heads.length
  | .resolve => (StreamIndex.X86_64.callTrace c.slotIndex x.1).length ≤ 13
  | .closeFrame => ∃ records, MuxEndFrame.X86_64.Traced rights c.finishFrame x.1 x.2.1 c.a.q.finish records ∧
    (MuxEndFrame.X86_64.entry c.finishFrame x.1 c.a.q.finish).length + records.cost +
      (MuxEndFrame.X86_64.resume c.finishFrame c.a.q.finish).length + (MuxEndFrame.X86_64.exitPath c.finishFrame x.1).length ≤ 2100 + 942*c.a.q.finish.kill.reset.nodes.length
  | .fail => ∃ tr, x.2.2 = some tr ∧ MuxError.X86_64.Bounded (c.inner c.a.q.error) tr

def Limits (rights : Rights) (c : Call) : List Stage → Report → Prop
  | [], [] => True
  | k :: ks, x :: xs => Within rights c x k ∧ Limits rights c ks xs
  | _, _ => False

def Bounded (rights : Rights) (c : Call) (tr : Report) :=
  localCost (route c) ≤ 320 ∧ Limits rights c (route c) tr

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal YamuxStream.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamIndex.X86_64.requirements ∧
    Discv5.Baseline.Equal MuxEndFrame.X86_64.requirements ∧
    Discv5.Baseline.Equal MuxError.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  YamuxStream.X86_64.requirements.termination ∧
    StreamIndex.X86_64.requirements.termination ∧
    MuxEndFrame.X86_64.requirements.termination ∧
    MuxError.X86_64.requirements.termination ∧
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ Bounded rights c tr ∧
    ∀ other v, Execution rights c s other v → v = u
def DisclosureClaim : Prop := Results (fun c s u => Value c s u ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim : Prop := Results Good

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .bin .or .q _ _ | .shift .shl .q _ (.imm8 6)
  | .lea .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .jcc .e _ | .jcc .ne _ | .jmp (.rel _)
  | .movx .zero .d .b _ _ | .jcc .b _ | .imulr .q _ _ _ | .jcc .ae _ | .bin .cmp .q _ _
  | .shift .shl .q _ (.imm8 27) | .shift .shl .q _ (.imm8 32) | .shift .shr .q _ (.imm8 32)
  | .shift .shl .q _ (.imm8 8) | .shift .shr .q _ (.imm8 8) | .shift .shr .q _ (.imm8 16)
  | .shift .shr .q _ (.imm8 24) | .shift .shr .q _ (.imm8 40) | .shift .shr .q _ (.imm8 48) | .shift .shr .q _ (.imm8 56)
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
    YamuxStream.X86_64.requirements.timing ∧
    StreamIndex.X86_64.requirements.timing ∧
    MuxEndFrame.X86_64.requirements.timing ∧
    MuxError.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.YamuxFrame.X86_64
