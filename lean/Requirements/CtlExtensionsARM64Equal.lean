import Models.CtlExtensionsARM64Contract

namespace Libp2p.CtlExtensions.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)


def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .str .W32 _ (.Offset _ _) | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .addSubImm .W64 .ADD _ _ _ false | .stp .W64 _ _ (.PreIndex .sp _)
  | .ldp .W64 false _ _ (.PostIndex .sp _) | .bl _ | .ldr .W64 .X64 false _ (.UnscaledOffset _ _)
  | .addSubImm .W64 .ADDS _ _ _ false | .bCond .EQ _
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .logicalShift .W64 .AND _ _ _ .LSL 0
  | .b _ | .moveWide .W64 .MOVN _ _ _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .bCond .CS _ | .cbz .W64 false _ _ | .cbz .W64 true _ _ | .bCond .NE _ | .bCond .CC _
  | .addSubImm .W64 .SUBS _ _ _ false | .addSubShift .W64 .SUB _ _ _ .LSL 0 => true
  | .ldr .W32 .B8 false _ (.RegOffset _ _ .UXTX 0) | .str .B8 _ (.RegOffset _ _ .UXTX 0)
  | .logicalImm .W64 .AND _ _ _ | .dataProc2 .W64 .LSLV _ _ _ | .tbz .W32 true _ 7 _ => true
  | .bitfield .W64 .UBFM _ _ 3 63 => true
  | .logicalImm .W64 .ORR _ _ _ => true
  | _ => false

def extra (b : Word) (s : State) (_q : Request) := (List.range 7).map (BehaviourPenalty.ARM64.traceAt (b+412) (arg s+24) (arg s + 32))

def tracePair (b : Word) (s : State) (q : Request) (xs : List Round) :=
  if repeated q then (penaltyPath.map (event b s q 0),extra b s q)
  else (events b s q xs,[])

def Execution (b : Word) (s t : State) (q : Request) (xs : List Round) :=
  Schedule q xs ∧
    if repeated q then
      ∃ u, Segment b s (penaltyPath.map (event b s q 0)) u ∧
        BehaviourPenalty.ARM64.Run (b+412) u t ∧
        BehaviourPenalty.ARM64.callTrace (b+412) u = extra b s q
    else Segment b s (events b s q xs) t ∧ t.pc = s.readReg64 .lr

def ABI (b : Word) (s t : State) (q : Request) :=
  if repeated q then (t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    ∃ u, Ready b s u q ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → t.readReg64 (.gpr i) = u.readReg64 (.gpr i)) ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → t.readVReg128 i = u.readVReg128 i))
  else Preserved s t

def FlagsResult (s t : State) (q : Request) :=
  t.fpsr = if repeated q then s.fpsr ||| BehaviourPenalty.ARM64.stickyBits (increment .arm64 q).2 else s.fpsr

def PublicTraceClaim : Prop := ∀ base s t q,
  CallBoundary base s q → CallBoundary base t q →
  ptr s = ptr t → arg s = arg t →
  ∃ xs left right, Execution base s left q xs ∧ Execution base t right q xs ∧ tracePair base s q xs = tracePair base t q xs

def Results (post : Word → State → State → Request → List Round → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ xs t, Execution b s t q xs ∧ post b s t q xs

def ReferenceClaim : Prop :=
  Results (fun _b s t q _ => ptr t = 0 ∧ t.mem = result s q ∧ FlagsResult s t q )
def ABIClaim : Prop :=
  Results (fun b s t q _ => ABI b s t q)
def MemoryClaim : Prop :=
  Results (fun _b s t q _ => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun b s t q xs => (tracePair b s q xs).1.length + (tracePair b s q xs).2.length ≤ 24 + 580 * (q.input.length+1) ∧
    ∀ ys u, Execution b s u q ys → u = t)
def DisclosureClaim : Prop :=
  Results (fun _b s t q _ => ptr t = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun b s t q _ => ABI b s t q ∧ FlagsResult s t q ∧ t.mem = result s q)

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

end Libp2p.CtlExtensions.ARM64
