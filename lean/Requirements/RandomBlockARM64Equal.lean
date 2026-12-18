import Models.RandomBlockARM64Trace
import Models.RandomBlockBounds

namespace Libp2p.RandomBlock.ARM64
open Arm64
open Crypto.ARM64.Imported

def msg (s : State) := material s.mem (s.readReg64 .x0)

def Run (b : Word) (d : Relocation) (s u v t : State) : Prop :=
  Segment b d (buffers b d s) 0 s 18 u ∧
  runToReturn (program (sha b d)) 4512 u = some v ∧
  Segment b d (buffers b d s) 18 v 21 t

def ABI (s t : State) : Prop :=
  nonvolatile t = nonvolatile s ∧ returnStable t = returnStable s ∧ t.sp = s.sp ∧
  t.pc = s.readReg64 .lr ∧ t.status = .Running

def Correct (b : Word) (d : Relocation) (s t : State) :=
  t.readReg64 .x0 = 0 ∧ Agreement (buffers b d s) s.mem t.mem

def Safe (b : Word) (d : Relocation) (s u v : State) :=
  CallerEntry (sha b d) u (msg s) 64 ∧ Returned (sha b d) u v ∧
  (∀ o, runWordsObserved (wholeCallCode 40) u = some (v,o) →
    ObservedDataFootprint (strictReadFootprint (sha b d) u (msg s)) (permissionWriteFootprint u) o) ∧
  (∀ i : Fin 21, Covered (buffers b d s) (touches (buffers b d s) i.val))

def Results (post : Word → Relocation → State → State → State → State → Prop) : Prop :=
  ∀ b d s, Entry b d s → ∃ u v t, Run b d s u v t ∧ post b d s u v t

def ReferenceClaim := ReferenceConformance ∧ Results (fun b d s _ _ t => Correct b d s t)
def ABIClaim := Results (fun _ _ s _ _ t => ABI s t)
def Footprint := Results (fun b d s _ _ t => Frame (buffers b d s) s.mem.read8 t.mem.read8)
def MemoryClaim := Crypto.Baseline.Stateless.Equal Crypto.ARM64.NativeRequirements.requirements ∧
  Results (fun b d s u v _ => Safe b d s u v) ∧ Footprint
def TerminationClaim := Results (fun b d s u v t =>
  ∀ x y z, Run b d s x y z → x = u ∧ y = v ∧ z = t)

def PublicTraceClaim : Prop :=
  ∀ b d s r, Entry b d s → Entry b d r → SamePlacement (buffers b d s) (buffers b d r) →
    s.readReg64 .lr = r.readReg64 .lr →
    ∀ u v t x y z, Run b d s u v t → Run b d r x y z →
    (∀ i : Fin 21, touches (buffers b d s) i.val = touches (buffers b d r) i.val) ∧
    t.pc = z.pc ∧ ∀ p q, runWordsObserved (wholeCallCode 40) u = some (v,p) →
      runWordsObserved (wholeCallCode 40) x = some (y,q) → p = q

def timingSafe (i : Instr) : Bool :=
  match i with
  | .stp .W64 .. | .ldp .W64 false .. | .ldr .W64 .X64 false .. | .str .X64 .. | .addSubImm .W64 ..
  | .moveWide .W64 .MOVZ .. | .bl .. | .ret .. => true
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


end Libp2p.RandomBlock.ARM64
