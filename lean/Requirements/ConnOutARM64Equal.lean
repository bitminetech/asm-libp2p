import Models.ConnOutARM64Contract

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)

def localTrace (b : Word) (s : State) (q : Request) :=
  initial b s ++ between b s ++ afterCall b s q

def Safe (b : Word) (s : State) (q : Request) : Prop :=
  ∀ o ∈ localTrace b s q, ∀ p n,
    (Access.read p n ∈ o.2 → ∀ j : Fin n, stackByte s (address p j.val)) ∧
    (Access.write p n ∈ o.2 → ∀ j : Fin n, changed s q (address p j.val))

/-- The five ordered trace segments include every nested retirement. -/
structure Path where
  entry : List Observation
  encode : List Observation
  middle : List Observation
  reserve : List NoiseOut.ARM64.Access
  exit : List Observation

def Path.count (p : Path) :=
  p.entry.length + p.encode.length + p.middle.length + p.reserve.length + p.exit.length

def Observed (b : Word) (s t : State) (q : Request) (path : Path) : Prop :=
  ∃ a u c v, Segment b s (initial b s) a ∧ MsPut.ARM64.CallBoundary (b-1568) a q.message ∧
    MsPut.ARM64.Run (b-1568) a u q.message ∧ Segment b u (between b s) c ∧
    NoiseOut.ARM64.Entry (b-14656) c ∧ NoiseOut.ARM64.Run (b-14656) c v ∧
    Segment b v (afterCall b s q) t ∧
    path = ⟨initial b s,MsPut.ARM64.events (b-1568) a q.message,between b s,
      NoiseOut.ARM64.callTrace (b-14656) c,afterCall b s q⟩

def PublicTraceClaim : Prop := ∀ b s t q r, CallBoundary b s q → CallBoundary b t r →
  SamePublic q r → s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 → s.sp = t.sp →
  ∃ l u path, Observed b s l q path ∧ Observed b t u r path

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q → ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop := Results (fun _ s t q =>
  t.readReg64 .x0 = status q ∧ t.mem = expected s q ∧
  (fits q → status q = 0 ∧ ∃ next, reservation q = .reserved q.used next ∧
    NoiseOut.Valid next ∧ next.used = q.used + (wire q).length) ∧
  (¬ fits q → status q = 1 ∧ ∀ a, connByte s a → t.mem.cells a = s.mem.cells a))

def ABIClaim : Prop := Results (fun _ s t _ => Preserved s t)
def MemoryClaim : Prop := Results (fun b s t q => Footprint s t q ∧ Safe b s q)
def TerminationClaim : Prop := Results (fun b s t q =>
  (∃ path, Observed b s t q path ∧ path.count ≤ 12*q.message.count + 70) ∧
    ∀ u, Run b s u q → u = t)
def EffectsClaim : Prop := Results (fun _ s t q => Preserved s t ∧ t.mem = expected s q)
def DisclosureClaim : Prop := Results (fun _ s t q =>
  t.readReg64 .x0 = status q ∧ t.mem = expected s q ∧ t.trace = s.trace)

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .ldr .W32 .B8 false _ (.RegOffset _ _ .UXTX 0) | .str .B8 _ (.RegOffset _ _ .UXTX 0)
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .cbz .W64 true _ _ | .bCond .EQ _ | .b _
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .addSubImm .W64 .ADD _ _ _ false
  | .moveWide .W64 .MOVZ _ _ _ | .ret .lr
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .bl _ => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal MsPut.ARM64.requirements ∧
    Discv5.Baseline.Equal NoiseOut.ARM64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnOut.ARM64
