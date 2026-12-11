import Proofs.ByteComparisonARM64Effects
import Proofs.ByteComparisonARM64Public

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address)
open Copy.ARM64 (Peer Spares)
open VarintLength.ARM64 (applyStateWrites)

def Serial (base : Address) (s t : State) : Prop :=
  Run base (invocationEvents base s) s t

def Result (s t : State) : Prop :=
  t.mem = outputMemory s (outcome s) ∧ t.readReg64 .x0 = statusWord (outcome s)

def ReferenceClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Result s t

def ABIClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    (∀ event ∈ invocationEvents base s, ∀ access ∈ event.2, InBounds s access) ∧
    (∀ a, ¬ (frameArea s).Contains a → ¬ (ByteEquality.ARM64.resultRegion s).Contains a →
      t.mem.read8 a = s.mem.read8 a)

def TerminationClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    StepsUntil (program base) (fun v => v.pc = s.readReg64 .lr) s t ∧
    t.pc = s.readReg64 .lr ∧ (invocationEvents base s).length ≤
      36 + 7 * (ByteEquality.ARM64.descriptor s).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ base s, Entry base s → ∀ slots : List (List Peer),
    slots.length = (invocationEvents base s).length + 1 →
    (∀ w ∈ slots.flatten, ∀ event ∈ invocationEvents base s, Spares w.1 event) →
    ∃ t, Serial base s t ∧ ABI s t ∧ Result s t ∧
      Scheduled base slots (invocationEvents base s) s (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop :=
  ∀ base s t, Entry base s → Entry base t → SamePublic s t →
    invocationEvents base s = invocationEvents base t

def DisclosureClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t ∧ Result s t ∧
    (leftLength s = rightLength s → (ByteEquality.ARM64.descriptor s).toJob.Valid → Cleared t)

def timingSafe : Instr → Bool
  | .stp .. | .ldp .. | .str .. | .addSubImm .. | .addSubShift .. | .logicalShift ..
  | .bCond .. | .moveWide .. | .b .. | .bl .. | .ret .. => true
  | _ => false

def EffectsClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    ByteEquality.ARM64.instructions.all ByteEquality.ARM64.timingSafe = true ∧ TerminationClaim
  effects := EffectsClaim

end Libp2p.ByteComparison.ARM64
