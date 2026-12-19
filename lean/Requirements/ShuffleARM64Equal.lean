import Models.ShuffleARM64Loop
import Models.ShuffleBounds

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported



def Covered (b : Word) (d r f : Relocation) (s : State) :=
  let q := buffers b d r f s
  ∀ i : Fin 28, ∀ p k : Nat,
    (19 ≤ i.val → i.val < 23 → p < q.count ∧ k < q.count) →
    ∀ a ∈ touches (q.plan p k) i.val, Within q a

def Results (post : Word → Relocation → Relocation → Relocation → State → State → Prop) : Prop :=
  ∀ b d r f s, Entry b d r f s → ∃ t, Run b d r f s t ∧ post b d r f s t

def ReferenceClaim := RandomBlock.ReferenceConformance ∧ Results
  (fun b d r f s t => t.readReg64 .x0 = 0 ∧ Result (buffers b d r f s) s.mem t.mem (buffers b d r f s).count)
def ABIClaim := Results (fun _ _ _ _ s t => RandomBelow.ARM64.ABI s t)
def Footprint := Results (fun b d r f s t => Delta (buffers b d r f s).Writes s.mem t.mem)
def MemoryClaim := Discv5.Baseline.Equal RandomBelow.ARM64.requirements ∧ Footprint ∧
  (∀ b d r f s, Entry b d r f s → Covered b d r f s) ∧
  (∀ b d r f s u, Entry b d r f s → Ready b d r f s u →
    RandomBelow.ARM64.Entry (draw b d) r f u)
def TerminationClaim := Results (fun b d r f s t =>
  ∀ v, Run b d r f s v → v = t)

def PublicTraceClaim : Prop :=
  RandomBelow.ARM64.PublicTraceClaim ∧
  (∀ b d r f s u, Ready b d r f s u →
    RandomBelow.ARM64.buffers (draw b d) r f u = (buffers b d r f s).inner ∧
    u.readReg64 .lr = b + 64) ∧
  ∀ b d r f s u, Entry b d r f s → Entry b d r f u →
    SamePlacement (buffers b d r f s) (buffers b d r f u) → s.readReg64 .lr = u.readReg64 .lr →
    Disclosed (buffers b d r f s) (buffers b d r f u) s.mem u.mem →
    (let q := buffers b d r f s
     let q' := buffers b d r f u
     choices (q.key s.mem) (q.counter s.mem) q.count =
       choices (q'.key u.mem) (q'.counter u.mem) q'.count ∧
     (∀ p k j, touches (q.plan p k) j = touches (q'.plan p k) j) ∧
     ∀ t v, Run b d r f s t → Run b d r f u v → t.pc = v.pc)


def timingSafe (i : Instr) : Bool :=
  match i with
  | .stp .W64 .. | .ldp .W64 false .. | .ldr .W64 .X64 false .. | .str .X64 ..
  | .ldr .W32 .W32 false .. | .str .W32 .. | .addSubImm .W64 .. | .addSubShift .W64 ..
  | .moveWide .W64 .MOVZ .. | .bl .. | .ret .. | .b .. | .bCond .LS .. => true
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


end Libp2p.Shuffle.ARM64
