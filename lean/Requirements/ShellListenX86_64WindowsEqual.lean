import Models.ShellListenContract
import Models.ShellListenX86_64WindowsDispatch
namespace Libp2p.ShellListen.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


open Discv5.Baseline

def Outcomes (extra : Cpu → Request → Prop) :=
  ∀ r b s q, Boundary r b s q → Grants r s q → Linked r b s q → ServiceMap r b s q →
    Executed r b s q ∧ extra s q

def Callees := Equal (ShellSockaddr.X86_64.requirements .windows) ∧
  Equal (ShellAddress.X86_64.requirements .windows) ∧ Equal ShellSocket.X86_64.Windows.requirements

def ReferenceClaim := Outcomes (fun _ q => ∀ d, Effects .windows q d)
def ABIClaim := Outcomes (fun s _ => (frame s).toNat % 16 = 0)
def MemoryClaim := Outcomes (fun _ q => ∀ d, Bounded .windows q d)
def TerminationClaim := Outcomes (fun _ q => OptionBound q)
def EffectsClaim := Outcomes (fun _ q => ∀ d, Effects .windows q d)

/-- Capacity and address family are public. The native replies select
    the failure edges. Each execution includes the exact instruction
    and memory traces on both sides of every native or internal call. -/
def PublicTraceClaim := Outcomes (fun _ q => Schedule q)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .mov _ _ _ | .lea _ _ _ | .call (.rel _)
  | .push .q (.reg _) | .pop .q (.reg _) | .movx .sign .q .d .rax (.reg .rax)
  | .bin .and .q _ _ | .un .neg .q (.reg .rax) | .jcc .ae _ | .jcc .s _
  | .jcc .ne _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim ∧ Callees
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellListen.X86_64.Windows
