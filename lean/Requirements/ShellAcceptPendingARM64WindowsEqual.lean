import Models.ShellAcceptPendingARM64WindowsDispatch
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


open Discv5.Baseline

def Outcomes (extra : State → Request → Prop) :=
  ∀ b s q, Boundary b s q → Linked b s q → ServiceMap b s q →
    Executed b s q ∧ extra s q

def Callees := Equal (ShellAddress.ARM64.requirements .windows) ∧ Equal ShellAcceptOne.ARM64.Windows.requirements

def ReferenceClaim := Outcomes (fun _ q => Reservation q)
def ABIClaim := Outcomes (fun s _ => (frame s).toNat % 16 = 0)
def MemoryClaim := Outcomes (fun _ q => ∀ d, Bounds .windows q d)
def TerminationClaim := Outcomes (fun _ q => checkedSlots q ≤ 16)
def EffectsClaim := Outcomes (fun _ q => ∀ d, Effects .windows q d)

/-- Only room and the public occupancy bits control the search. The
    service result sign and peer address control subsequent branches. -/
def PublicTraceClaim := Outcomes (fun _ q => SameSchedule q)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .cbz .W64 _ _ _
  | .moveWide .W64 _ _ _ _ | .ldr .W64 .X64 false _ _
  | .moveWide .W32 _ _ _ _ | .ldr .W32 .W32 false _ _ | .bitfield .W64 .SBFM .x0 .x0 0 31
  | .bCond .CC _ | .bCond .LT _ | .bCond .NE _ | .bCond .EQ _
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

end Libp2p.ShellAcceptPending.ARM64.Windows
