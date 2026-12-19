import Requirements.ConnCloseX86_64Pairs
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def localSteps (c : Call) :=
  (beginEvents c).length + (restoreEvents c).length +
  if active c.a.q then
    (teardownCallEvents c).length + (markEventsAll c).length + (notifyEvents c).length
  else 0

def Bounded (c : Call) (tr : Report) :=
  localSteps c ≤ 37 ∧ ∀ log, tr = some log →
    ConnTeardown.X86_64.Bounded (c.inner c.a.q.close) log.teardown.2.1 ∧
    (ConnHandle.X86_64.trace c.makeHandle log.handle.1 c.a.q.pick).length ≤ 30 ∧ (ConnSendClose.X86_64.events c.send log.send.1 c.a.q.send).length ≤ 23

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal ConnHandle.X86_64.requirements ∧
  Discv5.Baseline.Equal ConnTeardown.X86_64.requirements ∧
  Discv5.Baseline.Equal ConnSendClose.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  ConnHandle.X86_64.requirements.termination ∧
  ConnTeardown.X86_64.requirements.termination ∧
  ConnSendClose.X86_64.requirements.termination ∧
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
    ConnHandle.X86_64.requirements.timing ∧
    ConnTeardown.X86_64.requirements.timing ∧
    ConnSendClose.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnClose.X86_64
