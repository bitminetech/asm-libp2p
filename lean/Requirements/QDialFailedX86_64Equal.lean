import Requirements.QDialFailedX86_64Pairs
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def localSteps (c : Call) :=
  (beginEvents c).length + (testEvents c).length + (restoreEvents c).length +
  if offset c.a.q = 0 ∨ masked c.a.q = 0 then 0 else
    (phaseEvents c).length + if phase c.a.q ≠ 1 then 0 else
      (translateEvents c).length + (prepareEvents c).length + (freeEvents c).length

def Bounded (c : Call) (tr : Report) :=
  localSteps c ≤ 35 ∧ (Conn.X86_64.trace c.search tr.search.1 c.a.q.lookup.geometry).length ≤ 37 ∧
  (∀ d t log u, tr.teardown = some (d,t,log,u) →
    ConnTeardown.X86_64.Bounded (c.inner c.a.q.close) log)

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal Conn.X86_64.requirements ∧
  Discv5.Baseline.Equal QReason.X86_64.requirements ∧
  Discv5.Baseline.Equal ConnTeardown.X86_64.requirements ∧
  Discv5.Baseline.Equal ConnFree.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  Conn.X86_64.requirements.termination ∧
  QReason.X86_64.requirements.termination ∧
  ConnTeardown.X86_64.requirements.termination ∧
  ConnFree.X86_64.requirements.termination ∧
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ Bounded c tr ∧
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
    Conn.X86_64.requirements.timing ∧
    QReason.X86_64.requirements.timing ∧
    ConnTeardown.X86_64.requirements.timing ∧
    ConnFree.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QDialFailed.X86_64
