import Requirements.CheckEventARM64Execution

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


def Results (post : Call → State → State → Prop) :=
  ∀ c s, Entry c s → ∃ xs u, Execution c s xs u ∧ post c s u

def ReferenceClaim := Results (fun c _ u => u.readReg64 .x0 = (status c.a.q))
def ABIClaim := Results ABI
def MemoryClaim := Discv5.Baseline.Equal CheckAddr.ARM64.requirements ∧
  Results (fun c s u => Same c s u.mem)
def TerminationClaim :=
  ∀ c s, Entry c s → ∃ xs u, Execution c s xs u ∧ Bounded c xs ∧
    ∀ ys v, Execution c s ys v → v = u

/-- The same public control fields and pointers determine all observations.
    Unread event bytes, private node fields, and the old stack contents may vary. -/
def PublicTraceClaim :=
  ∀ c s t, Entry c s → Entry c t →
    ∃ xs u v, Execution c s xs u ∧ Execution c t xs v
def DisclosureClaim := Results (fun c s u => u.readReg64 .x0 = (status c.a.q) ∧ Same c s u.mem) ∧ PublicTraceClaim
def EffectsClaim := Results Good

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .str .W64 _ _ | .addSubImm .W64 .ADD _ _ _ false
  | .addSubImm .W64 .SUB _ _ _ false | .logicalImm .W64 .AND _ _ _
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .bitfield .W64 .UBFM _ _ _ _
  | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .cbz .W64 _ _ _ | .b _
  | .ldr .W32 .B8 false _ _ | .addSubImm .W64 .SUBS _ _ _ false
  | .bCond .EQ _ | .bCond .NE _ | .bCond .CC _ | .bCond .CS _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .bl _ | .ret .lr => true
  | _ => false


def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    CheckAddr.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.CheckEvent.ARM64
