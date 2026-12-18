import Models.ScoreDecayARM64Contract

namespace Libp2p.ScoreDecay.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUB _ _ _ false
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .moveWide .W64 .MOVZ _ _ _ | .logicalImm .W64 .AND _ _ 2
  | .bitfield .W64 .UBFM _ _ 32 63 | .bitfield .W64 .UBFM _ _ 58 57
  | .cbz .W64 false _ _ | .b _ | .bl _ | .ret .lr => true
  | _ => false

def ControlRead (s : State) (q : Request) (a : Word) :=
  ∃ n x, Meta q n x ∧ a = ptr s+word n

def StackWord (s : State) (a : Word) :=
  a = frame s ∨ a = frame s+8

def Safe (b : Word) (s : State) (q : Request) (e : Edge) :=
  ∀ o ∈ traceAt b (ptr s) (frame s) q e,
    ∀ a ∈ o.2, match a with
      | .read p w => w = 8 ∧ (ControlRead s q p ∨ StackWord s p)
      | .write p w => w = 8 ∧ StackWord s p

def Bounded (b : Word) (s : State) (q : Request) (e : Edge) :=
  (traceAt b (ptr s) (frame s) q e).length ≤ 16 ∧ (e.work q).length ≤ 1 ∧
  ∀ j ∈ e.work q, Slot q j ∧ ∀ w t u, Child b s e j w t u →
    (Decay.ARM64.callTrace (decayBase b) t).length ≤ 11

def PublicTraceClaim : Prop := ∀ b s t q v,
  Boundary b s q v → Boundary b t q v →
  ptr s = ptr t → frame s = frame t →
  ∃ x y, Run b s q v x ∧ Run b t q v y ∧
    ∀ e ∈ route q, traceAt b (ptr s) (frame s) q e = traceAt b (ptr t) (frame t) q e ∧
      ∀ j ∈ e.work q, ∀ w u m f g, Child b s e j w u m → Child b t e j w f g →
        Decay.ARM64.callTrace (decayBase b) u = Decay.ARM64.callTrace (decayBase b) f

def Results (post : Word → State → State → Request → Store → Prop) : Prop :=
  ∀ b s q v, Boundary b s q v → ∃ t, Run b s q v t ∧ post b s t q v

def ReferenceClaim := Results (fun _ s t q v =>
  t.readReg64 .x0 = 0 ∧ Snapshot q (reference (fun (w : Store) n => w n) ScoreDecay.write decay q v)
    (view s t.mem) ∧ Footprint s t q)
def ABIClaim := Results (fun _ s t _ _ => Preserved s t)
def MemoryClaim := Results (fun b s t q _ => Footprint s t q ∧
  (∀ e ∈ route q, Safe b s q e) ∧ Discv5.Baseline.Equal Decay.ARM64.requirements)
def TerminationClaim := Results (fun b s t q v =>
  (route q).length ≤ budget q ∧ (∀ e ∈ route q, Bounded b s q e) ∧
  ∀ u, Run b s q v u → u = t)
def EffectsClaim := Results (fun _ s t q _ => Preserved s t ∧ Footprint s t q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  disclosure := ReferenceClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  timing := instructions.all timingSafe = true ∧ Decay.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreDecay.ARM64
