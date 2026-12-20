import Requirements.PeerScoreRISCV64Access
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



structure Entry (c : Call) (p : Mapping) (s : Machine) : Prop where
  env : Boundary c p s
  linked : Linked c p s

def Execution (c : Call) (s : Machine) (f : File) (es : List Observation) (u : Machine) (g : File) :=
  Path c s f es u g ∧ u.regs.get? .PC = some c.caller

def Value (c : Call) (p : Mapping) (u : Machine) :=
  u.regs.get? .x10 = some (reference .riscv64 c.a.q).1 ∧
  ∀ i < 8, (p.view u).byteAt (c.a.output + word i) =
    (((reference .riscv64 c.a.q).2 >>> (8 * i)).setWidth 8)

def ABI (c : Call) (p : Mapping) (s : Machine) (f : File) (u : Machine) (g : File) :=
  Restored c s u ∧ Preserved f g ∧ Stable p s u

def Results (post : Call → Mapping → Machine → File → List Observation → Machine → File → Prop) :=
  ∀ c p s f, Entry c p s → ∀ es u g, Execution c s f es u g → post c p s f es u g

def ReferenceClaim := Results (fun c p _ _ _ u _ => Value c p u)
def ABIClaim := Results (fun c p s f _ u g => ABI c p s f u g)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PeerIdx.RISCV64.requirements ∧
  Discv5.Baseline.Equal Params.RISCV64.requirements ∧
  Discv5.Baseline.Equal PeerTopicAt.RISCV64.requirements ∧
  Discv5.Baseline.Equal IpCount.RISCV64.requirements ∧
  Results (fun c p s _ es u _ => Safe c es ∧ Same c p s u)

def TerminationClaim : Prop :=
  PeerIdx.RISCV64.requirements.termination ∧
  Params.RISCV64.requirements.termination ∧
  PeerTopicAt.RISCV64.requirements.termination ∧
  IpCount.RISCV64.requirements.termination ∧
  ∀ c p s f, Entry c p s → ∃ es u g, Execution c s f es u g ∧
    es.length ≤ instructionBound c.a.q ∧
    ∀ xs v h, Execution c s f xs v h → v = u ∧ h = g ∧ xs = es

/-- Private frame and output. State and time can be shared read-only. -/
def ConcurrencyClaim := Results (fun c p s _ es u _ =>
  ∀ other : Word → Prop, (∀ x, other x → ¬c.owned x) →
    (∀ x, other x → p.ordinary x → u.mem.get? x.toNat = s.mem.get? x.toNat) ∧
    ∀ o ∈ es, ∀ a n, o.data = some (a,n) → ∀ x, covers a n x → other x → c.a.readable a n)

def PublicTraceClaim : Prop :=
  ∀ c, ∃ es, ∀ p s f, Entry c p s → ∀ xs u g, Execution c s f xs u g → xs = es

def DisclosureClaim : Prop := PublicTraceClaim ∧
  Results (fun c p s _ _ u _ => Value c p u ∧ Same c p s u)

def EffectsClaim := Results (fun c p s f _ u g =>
  Value c p u ∧ Same c p s u ∧ ABI c p s f u g ∧ u.sailOutput = s.sailOutput)

/-- The timing model counts architectural retirements on public operands.
    In particular it makes no cycle claim for division or floating point. -/
def timingSafe : instruction → Bool
  | .UTYPE (_,_,.LUI) | .JAL _ | .JALR _ | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .BTYPE _
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .DIV (_,_,_,true)
  | .LOAD_FP (_,_,_,8) | .STORE_FP (_,_,_,8) | .F_UN_F_TYPE_D (_,_,.FMV_D_X)
  | .F_UN_RM_XF_TYPE_D (_,_,_,.FCVT_D_LU) | .F_BIN_F_TYPE_D (_,_,_,.FMIN_D)
  | .F_BIN_X_TYPE_D (_,_,_,.FEQ_D) | .F_BIN_X_TYPE_D (_,_,_,.FLT_D)
  | .F_BIN_RM_TYPE_D (_,_,_,_,.FADD_D) | .F_BIN_RM_TYPE_D (_,_,_,_,.FSUB_D)
  | .F_BIN_RM_TYPE_D (_,_,_,_,.FMUL_D) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun x => timingSafe x.scalar) = true ∧
    PeerIdx.RISCV64.requirements.timing ∧
    Params.RISCV64.requirements.timing ∧
    PeerTopicAt.RISCV64.requirements.timing ∧
    IpCount.RISCV64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.PeerScore.RISCV64
