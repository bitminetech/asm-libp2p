import Requirements.BehaviourPenaltyARM64Equal
import Requirements.HeapFreeARM64Equal
import Models.ScoreInvalidARM64Contract

namespace Libp2p.ScoreInvalid.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUB _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUBS _ _ _ false
  | .tbz .W32 _ _ _ _ | .logicalImm .W64 .AND _ _ _ | .logicalImm .W64 .ORR _ _ _
  | .bCond .EQ _ | .bCond .HI _ | .bCond .CC _
  | .bCond .NE _ | .logicalImm .W64 .ANDS _ _ _ | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .ldr .W32 .B8 false _ (.RegOffset _ _ .UXTX 0) | .str .B8 _ (.RegOffset _ _ .UXTX 0)
  | .bCond .CS _ | .logicalShift .W32 .ORR _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ _
  | .bitfield .W64 .UBFM _ _ 32 63
  | .cbz .W64 false _ _ | .ldr .W32 .W32 false _ (.RegOffset _ _ .UXTX 2)
  | .bitfield .W64 .UBFM _ _ 32 31 | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .b _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def extra (b : Word) (s : State) (q : Request) := (List.range 7).map (BehaviourPenalty.ARM64.traceAt (b+88) (arg s+16) (cell (ptr s) q))

def events (b : Word) (s : State) (q : Request) :=
  (visits b s q, if active q then extra b s q else [])

def Execution (b : Word) (s t : State) (q : Request) :=
  ∃ u, Segment b s (visits b s q) u ∧
    if active q then BehaviourPenalty.ARM64.Run (b+88) u t ∧
      BehaviourPenalty.ARM64.callTrace (b+88) u = extra b s q else t = u

def ABI (b : Word) (s t : State) (q : Request) :=
  if active q then (t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    ∃ u, Ready b s u q ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → t.readReg64 (.gpr i) = u.readReg64 (.gpr i)) ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → t.readVReg128 i = u.readVReg128 i))
  else Preserved s t

def FlagsResult (s t : State) (q : Request) :=
  t.fpsr = if active q then s.fpsr ||| BehaviourPenalty.ARM64.stickyBits (increment .arm64 q).2 else s.fpsr

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t →
  ∃ left right, Execution base s left q ∧ Execution base t right q ∧ events base s q = events base t q

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Execution b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q ∧ FlagsResult s t q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun b s t q => ABI b s t q)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q => (events b s q).1.length + (events b s q).2.length ≤ 40 ∧
    ∀ u, Execution b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q => ptr t = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun b s t q => ABI b s t q ∧ FlagsResult s t q ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
    ++ BehaviourPenalty.ARM64.requirements.image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ BehaviourPenalty.ARM64.TimingClaim ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreInvalid.ARM64
