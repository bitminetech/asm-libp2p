import Models.ShellFlushARM64MacOSReport
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


open ShellConnEvent (Valid Fits)
open Discv5.Baseline

def Executed (τ : Word) (b : Word) (s : State) (q : ShellConnEvent.Request) (l : ShellDrop.Lease) (send : Service) :=
  let res := reference q (used s) send
  let out := fun t => Preserved s t ∧ Output τ s q res t ∧ Unchanged τ s q t
  launch τ b s q l send out (report b s q l res out)

def Outcomes (extra : State → ShellConnEvent.Request → ShellDrop.Lease → Service → Prop) :=
  ∀ τ b s q l send, Boundary τ b s q l → Linked τ b s q l →
    Permitted 35 (used s) send →
      Executed τ b s q l send ∧ extra s q l send

def Callees := Equal ShellMove.ARM64.requirements ∧ Equal ShellConnEvent.ARM64.requirements ∧
  Equal ShellDrop.ARM64.MacOS.requirements

def ReferenceClaim := Outcomes (fun s q _ send =>
  (reference q (used s) send).sent = ((plan q (used s) send).map credited).sum)
def ABIClaim := Outcomes (fun s _ _ _ => (frame s).toNat % 16 = 0)
def MemoryClaim := Outcomes (fun s q _ send =>
  ∀ ev ∈ completions q (reference q (used s) send), Valid ev ∧ Fits ev)
def TerminationClaim := Outcomes (fun s q _ send =>
  (plan q (used s) send).length ≤ used s ∧
    (reference q (used s) send).sent ≤ used s ∧ used s ≤ 1073741824)
def EffectsClaim := Outcomes (fun s q l send =>
  let res := reference q (used s) send
  used s ≠ 0 → q.room < 64 → res = ⟨1,0,0⟩ ∧ plan q (used s) send = [] ∧
    finish Memory.write64 (fun _ _ => s.mem) (context s) (events s) q (used s) res s.mem = s.mem ∧
    completions q res = [] ∧ released l res = [])

/-- Branches and addresses depend on the public lengths, pointers and OS
    replies. No transmitted byte enters the plan or selects a completion. -/
def PublicTraceClaim := Outcomes (fun s q _ send =>
  ∀ t a, used t = used s → ShellConnEvent.Request.room a = q.room →
    plan a (used t) send = plan q (used s) send ∧
    reference a (used t) send = reference q (used s) send)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ _ | .logicalShift _ .ORR _ _ _ .LSL 0
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .cbz .W64 _ _ _
  | .moveWide .W64 _ _ _ _ | .ldr .W64 .X64 false _ _
  | .moveWide .W32 _ _ _ _ | .ldr .W32 .W32 false _ _ | .bitfield .W64 .SBFM .x0 .x0 0 31
  | .bCond .CC _ | .bCond .HI _ | .bCond .NE _ | .bCond .EQ _
  | .b _ | .system false 0 | .bl _ | .ret .lr => true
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

end Libp2p.ShellFlush.ARM64.MacOS
