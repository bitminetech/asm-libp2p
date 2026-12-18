import Models.ShellUdpReadARM64WindowsDispatch
namespace Libp2p.ShellUdpRead.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


open Discv5.Baseline

def Outcomes (extra : State → Request → Service → Prop) :=
  ∀ b s q read, Boundary b s q → Linked b s q → Permitted read →
    Executed b s q read ∧ extra s q read

def Callees := Equal (ShellAddress.ARM64.requirements .windows)

def ReferenceClaim := Outcomes (fun _ q read =>
  Plan .windows read q (reference .windows q read))
def ABIClaim := Outcomes (fun s _ _ => (frame s).toNat % 16 = 0)
def MemoryClaim := Outcomes (fun _ q read => Footprint q (reference .windows q read))
def TerminationClaim := Outcomes (fun _ q read =>
  attempts (reference .windows q read) ≤ q.room / 64)
def EffectsClaim := Outcomes (fun _ q read =>
  q.room < 2112 → reference .windows q read = .full)

/-- At a fixed event-list shape and socket, public reply lengths and sender
    fields determine the entire sequence of receive attempts and address
    conversions. The payload is only written by the native service. -/
def PublicTraceClaim := Outcomes (fun _ q read =>
  ∀ other : Service, (∀ c, (read c).shape = (other c).shape) →
    schedule (reference .windows q read) = schedule (reference .windows q other))

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .cbz .W64 _ _ _
  | .moveWide .W64 _ _ _ _ | .ldr .W64 .X64 false _ _
  | .moveWide .W32 _ _ _ _ | .ldr .W32 .W32 false _ _ | .bitfield .W64 .SBFM .x0 .x0 0 31
  | .bCond .CC _ | .bCond .HI _ | .bCond .NE _ | .bCond .EQ _
  | .logicalImm .W64 .AND _ _ _ | .b _ | .system false 0 | .bl _ | .ret .lr => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim ∧ Callees
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ MemoryClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ShellUdpRead.ARM64.Windows
