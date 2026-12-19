import Requirements.OnDisconnectRISCV64Pairs
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def RoundBound (c : Call) (p : Mapping) (r : Round) (x : Record) :=
  (PeerOther.RISCV64.events p x.1 c.other c.a.state (c.frame+64) (c.frame+80) c.a.q.connections (first c.a.q) r.entries).length ≤ 11 * r.entries.length + 10 ∧
  ConnClose.RISCV64.Bounded (c.inner r.request) x.2

def LoopBound (c : Call) (p : Mapping)  : List Round → List Record → Prop
  | [], [x] => RoundBound c p c.a.q.last x
  | r::rs, x::xs => RoundBound c p r x ∧ LoopBound c p rs xs
  | _, _ => False

def Bounded (c : Call) (p : Mapping) (tr : Report) :=
  (beginEvents c).length + (checkEvents c).length + (setupEvents c).length +
    (restoreEvents c).length ≤ 32 ∧
  (∀ last, (probeEvents c).length + (selectEvents c last).length + (retryEvents c).length ≤ 20) ∧
  (Peer.RISCV64.trace c.peerSearch p tr.1).length ≤ 50 ∧
  (if lookup c.a.q = 0 then tr.2 = []
   else tr.2.length = c.a.q.secondary.length + 1 ∧ LoopBound c p c.a.q.secondary tr.2)

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ post c p s u

def ReferenceClaim : Prop := Results (fun c p s u => Value c p s u)
def ABIClaim : Prop := Results (fun c p s u => ABI c p s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal Peer.RISCV64.requirements ∧
  Discv5.Baseline.Equal PeerOther.RISCV64.requirements ∧
  Discv5.Baseline.Equal ConnClose.RISCV64.requirements ∧ Results (fun c p s u => Same c p s u)
def TerminationClaim : Prop :=
  Peer.RISCV64.requirements.termination ∧
    PeerOther.RISCV64.requirements.termination ∧
    ConnClose.RISCV64.requirements.termination ∧
  ∀ c p s, Entry c p s → ∃ tr u, Execution c p s tr u ∧ Bounded c p tr ∧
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
    Peer.RISCV64.requirements.timing ∧
    PeerOther.RISCV64.requirements.timing ∧
    ConnClose.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnDisconnect.RISCV64
