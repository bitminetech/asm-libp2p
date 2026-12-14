import Requirements.MsIsARM64

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open Copy.ARM64 (Peer Spares)
open VarintLength.ARM64 (applyStateWrites)
open ByteComparison.ARM64 (platform)

def Serial (base : Address) (s t : State) : Prop := Run base (trace base s) s t

def Result (s t : State) : Prop :=
  t.readReg64 .x0 = 0 ∧ t.mem.read64 (output s) = result s

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.sp = s.sp ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧ Stable s t

def Frame (s t : State) : Prop :=
  ∀ a, ¬ (protectedStack s).Contains a → ¬ (resultRegion s).Contains a →
    t.mem.read8 a = s.mem.read8 a

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Result s t

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Frame s t ∧
  ∀ e ∈ trace base s, ∀ a ∈ e.2, Granted s a

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧
  t.pc = s.readReg64 .lr ∧ (trace base s).length ≤ 952

def ConcurrencyClaim : Prop := ∀ base s, Entry base s → ∀ slots : List (List Peer),
  slots.length = (trace base s).length + 1 →
  (∀ w ∈ slots.flatten, ∀ event ∈ trace base s, Spares w.1 event) →
  ∃ t, Serial base s t ∧ ABI s t ∧ Result s t ∧
    Scheduled base slots (trace base s) s (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  SamePublic s t → trace base s = trace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧
  Result s t ∧ Frame s t ∧ platform t = platform s

def fixedCost : Instr → Bool
  | .stp .. | .ldp .. | .ldr .. | .str .. | .addSubImm .. | .addSubShift ..
  | .logicalShift .. | .bCond .. | .moveWide .. | .bl .. | .ret .. => true
  | _ => false

def TimingClaim : Prop :=
  instructions.all fixedCost = true ∧
    ByteComparison.ARM64.instructions.all ByteComparison.ARM64.timingSafe = true ∧
    ByteEquality.ARM64.instructions.all ByteEquality.ARM64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧
  ABI s t ∧ ∀ a, t.mem.perm a = s.mem.perm a

def requirements : Requirements where
  image := arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.MsIs.ARM64
