import Proofs.Baseline
import Models.PBSizeARM64Execution

namespace Libp2p.PBSize.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites)

def fieldInput (s : State) : UInt64 :=
  UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat

def lengthInput (s : State) : UInt64 :=
  UInt64.ofNat (s.mem.read64 (s.readReg64 .x1)).toNat

def invocationPath (s : State) : List (Fin 23) := callPath (fieldInput s) (lengthInput s)

def OutputApart (base : BitVec 64) (s : State) : Prop :=
  (∀ (i : Fin 23) (j : Fin 4) (k : Fin 8),
      sitePC base i + BitVec.ofNat 64 j.val ≠ s.readReg64 .x2 + BitVec.ofNat 64 k.val) ∧
  ∀ k : Fin 8, outsideWord (s.readReg64 .x0) (s.readReg64 .x2 + BitVec.ofNat 64 k.val) ∧
    outsideWord (s.readReg64 .x1) (s.readReg64 .x2 + BitVec.ofNat 64 k.val)

structure Entry (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = base
  image : ImageLoaded base s.mem
  running : s.status = .Running
  alignment : (s.readReg64 .x0).toNat % 8 = 0 ∧ (s.readReg64 .x1).toNat % 8 = 0 ∧
    (s.readReg64 .x2).toNat % 8 = 0 ∧ s.sp.toNat % 16 = 0
  readableField : s.mem.canRead (s.readReg64 .x0) 8 = true
  readableLength : s.mem.canRead (s.readReg64 .x1) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x2) 8 = true
  apart : OutputApart base s
  returnOutside : ∀ i : Fin 23, s.readReg64 .lr ≠ sitePC base i

def Serial (base : BitVec 64) (s t : State) : Prop :=
  Observed base (publicTrace s (invocationPath s)) s t

def WireLength (field length : UInt64) : Nat :=
  (EthLib.Networking.Encoding.Protobuf.encodeKey field.toNat 2).length +
    (EthLib.Networking.Encoding.Varint.encode length).length + length.toNat

def Output (s t : State) (n : Nat) : Prop :=
  if n < 2^64 then t.readReg64 .x0 = 0 ∧ t.mem.read64 (s.readReg64 .x2) = BitVec.ofNat 64 n
  else t.readReg64 .x0 = 5 ∧ t.mem.read64 (s.readReg64 .x2) = s.mem.read64 (s.readReg64 .x2)

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.sp = s.sp ∧
  t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
  ∀ r : BitVec 5, 7 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def Footprint (base : BitVec 64) (s : State) (a : BitVec 64) : Prop :=
  (∀ (i : Fin 23) (j : Fin 4), sitePC base i + BitVec.ofNat 64 j.val ≠ a) ∧
  outsideWord (s.readReg64 .x0) a ∧ outsideWord (s.readReg64 .x1) a ∧
  outsideWord (s.readReg64 .x2) a

def ReferenceClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Output s t (WireLength (fieldInput s) (lengthInput s))

def ABIClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    ∀ a, outsideWord (s.readReg64 .x2) a → t.mem.cells a = s.mem.cells a

def TerminationClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
    t.pc = s.readReg64 .lr ∧ (invocationPath s).length ≤ 105

def ConcurrencyClaim : Prop :=
  ∀ base s, Entry base s →
    ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = (invocationPath s).length + 1 →
    (∀ w ∈ slots.flatten, Footprint base s w.1) →
    ∃ serial final, Serial base s serial ∧
      Interleaves base (publicTrace s (invocationPath s)) slots s final ∧
      final = applyStateWrites serial slots.flatten ∧ ABI s final ∧
      Output s final (WireLength (fieldInput s) (lengthInput s))

def PublicTraceClaim : Prop :=
  ∀ base s t, Entry base s → Entry base t →
    fieldInput s = fieldInput t → lengthInput s = lengthInput t →
    s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
    s.readReg64 .x2 = t.readReg64 .x2 → s.readReg64 .lr = t.readReg64 .lr →
    ∃ a b, Serial base s a ∧ Serial base t b ∧
      publicTrace s (invocationPath s) = publicTrace t (invocationPath t)

def DisclosureClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ambient t = ambient s ∧
    Output s t (WireLength (fieldInput s) (lengthInput s)) ∧
    ∀ a, outsideWord (s.readReg64 .x2) a → t.mem.cells a = s.mem.cells a

def timingSafe : Instr → Bool
  | .ldr .. | .str .. | .logicalShift .. | .logicalImm .. | .addSubImm .. | .addSubShift ..
  | .bCond .. | .moveWide .. | .b .. | .bitfield .. | .ret .. => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ambient t = ambient s ∧
    ∀ a, t.mem.perm a = s.mem.perm a

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.PBSize.ARM64
