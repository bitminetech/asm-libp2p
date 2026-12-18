import Models.ShellUdpReadX86_64MacOSDispatch
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


open Discv5.Baseline

def Outcomes (extra : Cpu → Request → Service → Prop) :=
  ∀ r τ b s q read, Boundary r τ b s q → Linked r τ b s q → Permitted read →
    Executed r τ b s q read ∧ extra s q read

def Callees := Equal (ShellAddress.X86_64.requirements .macos)

def ReferenceClaim := Outcomes (fun _ q read =>
  Plan .macos read q (reference .macos q read))
def ABIClaim := Outcomes (fun s _ _ => (frame s).toNat % 16 = 0)
def MemoryClaim := Outcomes (fun _ q read => Footprint q (reference .macos q read))
def TerminationClaim := Outcomes (fun _ q read =>
  attempts (reference .macos q read) ≤ q.room / 64)
def EffectsClaim := Outcomes (fun _ q read =>
  q.room < 2112 → reference .macos q read = .full)

/-- At a fixed event-list shape and socket, public reply lengths and sender
    fields determine the entire sequence of receive attempts and address
    conversions. The payload is only written by the native service. -/
def PublicTraceClaim := Outcomes (fun _ q read =>
  ∀ other : Service, (∀ c, (read c).shape = (other c).shape) →
    schedule (reference .macos q read) = schedule (reference .macos q other))

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add _ _ _ | .bin .sub _ _ _ | .bin .test _ _ _ | .bin .xor _ _ _
  | .bin .cmp _ _ _ | .mov _ _ _ | .lea _ _ _ | .call (.rel _)
  | .push .q (.reg _) | .pop .q (.reg _) | .movx .sign .q .d .rax (.reg .rax)
  | .bin .and .q _ _ | .jcc .b _ | .jcc .a _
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

end Libp2p.ShellUdpRead.X86_64.MacOS
