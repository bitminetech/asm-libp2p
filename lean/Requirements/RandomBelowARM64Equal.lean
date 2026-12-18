import Models.RandomBelowARM64Entry
import Models.RandomBelowBounds

namespace Libp2p.RandomBelow.ARM64
open Arm64
open Crypto.ARM64.Imported

def Run (b : Word) (d ρ : Relocation) (s u v t : State) : Prop :=
  Segment b d (buffers b d ρ s) 0 s 6 u ∧
  (∃ h i, RandomBlock.ARM64.Run (draw b d) ρ u h i v) ∧
  ∃ w y, Segment b d (buffers b d ρ s) 6 v 11 w ∧
    Rounds b d (buffers b d ρ s) w 64 y ∧
    Segment b d (buffers b d ρ s) 19 y 23 t

def ABI (s t : State) : Prop :=
  nonvolatile t = nonvolatile s ∧ returnStable t = returnStable s ∧ t.sp = s.sp ∧
  t.pc = s.readReg64 .lr ∧ t.status = .Running

def Correct (b : Word) (d ρ : Relocation) (s t : State) :=
  t.readReg64 .x0 = 0 ∧ Agreement (buffers b d ρ s) s.mem t.mem

def Safe (b : Word) (d ρ : Relocation) (s u v : State) :=
  RandomBlock.ARM64.Entry (draw b d) ρ u ∧
  (∃ h i, RandomBlock.ARM64.Run (draw b d) ρ u h i v ∧
    RandomBlock.ARM64.Safe (draw b d) ρ u h i) ∧
  (∀ i : Fin 23, Covered (buffers b d ρ s) (touches (buffers b d ρ s) i.val))

def Results (post : Word → Relocation → Relocation → State → State → State → State → Prop) : Prop :=
  ∀ b d ρ s, Entry b d ρ s → ∃ u v t, Run b d ρ s u v t ∧ post b d ρ s u v t

def ReferenceClaim := RandomBlock.ReferenceConformance ∧ Results (fun b d ρ s _ _ t => Correct b d ρ s t)
def ABIClaim := Results (fun _ _ _ s _ _ t => ABI s t)
def Footprint := Results (fun b d ρ s _ _ t => Frame (buffers b d ρ s) s.mem.read8 t.mem.read8)
def MemoryClaim := Discv5.Baseline.Equal RandomBlock.ARM64.requirements ∧
  Results (fun b d ρ s u v _ => Safe b d ρ s u v) ∧ Footprint
def TerminationClaim := Results (fun b d ρ s u v t =>
  ∀ x y z, Run b d ρ s x y z → x = u ∧ y = v ∧ z = t)

def PublicTraceClaim : Prop :=
  ∀ b d ρ s r, Entry b d ρ s → Entry b d ρ r → SamePlacement (buffers b d ρ s) (buffers b d ρ r) →
    s.readReg64 .lr = r.readReg64 .lr →
    ∀ u v t x y z, Run b d ρ s u v t → Run b d ρ r x y z →
    (∀ i : Fin 23, touches (buffers b d ρ s) i.val = touches (buffers b d ρ r) i.val) ∧
      t.pc = z.pc ∧ ∀ h i h' i',
      RandomBlock.ARM64.Run (draw b d) ρ u h i v → RandomBlock.ARM64.Run (draw b d) ρ x h' i' y →
      ∀ p q, runWordsObserved (wholeCallCode 40) h = some (i,p) →
        runWordsObserved (wholeCallCode 40) h' = some (i',q) → p = q

def timingSafe (i : Instr) : Bool :=
  match i with
  | .stp .W64 .. | .ldp .W64 false .. | .ldr .W64 .X64 false .. | .str .X64 .. | .addSubImm .W64 ..
  | .moveWide .W64 .MOVZ .. | .bl .. | .ret ..
  | .bitfield .W64 .UBFM .. | .addSubShift .W64 .. | .condSelect .W64 .CSEL .. | .bCond .NE .. => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image linux
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := Footprint ∧ MemoryClaim
  publicTrace := PublicTraceClaim
  disclosure := ReferenceClaim ∧ Footprint ∧ PublicTraceClaim
  timing := (∀ d, (instructions d).all timingSafe = true) ∧
    Crypto.ARM64.NativeRequirements.Timing ∧ PublicTraceClaim
  effects := Footprint ∧ ABIClaim ∧ MemoryClaim


end Libp2p.RandomBelow.ARM64
