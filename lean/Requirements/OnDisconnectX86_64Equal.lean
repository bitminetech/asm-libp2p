import Requirements.OnDisconnectX86_64Pairs
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def RoundBound (c : Call) (r : Round) (x : Record) :=
  (PeerOther.X86_64.events c.other x.1 c.a.q.connections (first c.a.q) r.entries).length ≤ 11 * (r.entries.length + 1) + 7 ∧
  ConnClose.X86_64.Bounded (c.inner r.request) x.2

def LoopBound (c : Call)  : List Round → List Record → Prop
  | [], [x] => RoundBound c c.a.q.last x
  | r::rs, x::xs => RoundBound c r x ∧ LoopBound c rs xs
  | _, _ => False

def Bounded (c : Call) (tr : Report) :=
  (beginEvents c).length + (checkEvents c).length + (setupEvents c).length +
    (restoreEvents c).length ≤ 32 ∧
  (∀ last, (probeEvents c).length + (selectEvents c last).length + (retryEvents c).length ≤ 20) ∧
  (Peer.X86_64.trace c.search tr.1 c.a.q.peers).length ≤ 48 ∧
  (if lookup c.a.q = 0 then tr.2 = []
   else tr.2.length = c.a.q.secondary.length + 1 ∧ LoopBound c c.a.q.secondary tr.2)

def Results (post : Call → Cpu → Cpu → Prop) : Prop :=
  ∀ rights c s, Entry rights c s → ∃ tr u, Execution rights c s tr u ∧ post c s u

def ReferenceClaim : Prop := Results (fun c s u => Value c s u)
def ABIClaim : Prop := Results (fun _ s u => ABI s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal Peer.X86_64.requirements ∧
  Discv5.Baseline.Equal PeerOther.X86_64.requirements ∧
  Discv5.Baseline.Equal ConnClose.X86_64.requirements ∧ Results (fun c s u => Same c s u.mem)
def TerminationClaim : Prop :=
  Peer.X86_64.requirements.termination ∧
    PeerOther.X86_64.requirements.termination ∧
    ConnClose.X86_64.requirements.termination ∧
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
    Peer.X86_64.requirements.timing ∧
    PeerOther.X86_64.requirements.timing ∧
    ConnClose.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnDisconnect.X86_64
