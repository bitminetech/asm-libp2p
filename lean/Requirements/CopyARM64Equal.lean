import Proofs.Baseline
import Models.CopyARM64Contract

namespace Libp2p.Copy.ARM64

open Arm64

def accessSource (s : State) (sourceExtent stateExtent : Nat) (a : Nat) : Prop :=
  if (readJob s).mode = 0 then Within (s.readReg64 .x1).toNat sourceExtent a
  else Within (s.readReg64 .x2).toNat stateExtent a

def callPlan (s : State) : Nat × Option (Word × Word × Word) :=
  wordPlan (readJob s) (s.readReg64 .x1) (s.readReg64 .x2)

def callTrace (base : Word) (s : State) : List Event :=
  validationEvents base (s.readReg64 .x0) (readJob s) ++ outcomeEvents base (callPlan s)

structure Entry (base : Word) (s : State) (sourceExtent stateExtent : Nat) : Prop where
  pc : s.pc = sitePC base 0
  image : ImageLoaded base s.mem
  live : s.status = .Running
  descriptorAlignment : (s.readReg64 .x0).toNat % 8 = 0
  descriptorFit : (s.readReg64 .x0).toNat + 48 < 2^64
  stackAlignment : s.sp.toNat % 16 = 0
  layout : Layout (readJob s).toJob (s.readReg64 .x1).toNat (s.readReg64 .x2).toNat
  distinct : s.readReg64 .x1 ≠ s.readReg64 .x2
  emptySeparate : sourceExtent = 0 →
    ¬Within (s.readReg64 .x2).toNat stateExtent (s.readReg64 .x1).toNat
  sourceMatch : (readJob s).sourceExtent.toNat = sourceExtent
  stateMatch : (readJob s).stateExtent.toNat = stateExtent
  descriptorRead : readableDescriptor s
  buffers : BufferRights base s sourceExtent stateExtent
  returnOutside : ∀ site : Site, s.readReg64 .lr ≠ sitePC base site

def Serial (base : Word) (s t : State) : Prop := Observed base (callTrace base s) s t

def ABI (s t : State) : Prop := t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ Preserves s t

def expected (s : State) : Nat × Copy.Memory :=
  runJob (byteView s.mem) (readJob s).toJob (s.readReg64 .x1).toNat (s.readReg64 .x2).toNat

def Result (s t : State) : Prop :=
  t.readReg64 .x0 = BitVec.ofNat 64 (expected s).1 ∧ Shadow t.mem (expected s).2

def Capacity (job : WordJob) : Prop :=
  job.destinationOffset.toNat + job.count.toNat ≤ job.stateExtent.toNat ∧
    job.sourceOffset.toNat + job.count.toNat ≤
      (if job.mode = 0 then job.sourceExtent else job.stateExtent).toNat

def ReferenceClaim : Prop :=
  ∀ base s sourceExtent stateExtent, Entry base s sourceExtent stateExtent → ∃ t,
    Serial base s t ∧ Result s t ∧
      ((expected s).1 ≠ 0 → t.mem = s.mem) ∧
      (Capacity (readJob s) → (expected s).1 ≠ 1)

def ABIClaim : Prop :=
  ∀ base s sourceExtent stateExtent, Entry base s sourceExtent stateExtent →
    ∃ t, Serial base s t ∧ ABI s t

def AccessWithin (s : State) (sourceExtent stateExtent : Nat) (access : DataAccess) : Prop :=
  ∀ i < access.count,
    let address := access.address.toNat + i
    address < 2^64 ∧
    if access.write then Within (s.readReg64 .x2).toNat stateExtent address
    else Within (s.readReg64 .x0).toNat 48 address ∨ accessSource s sourceExtent stateExtent address

def MemoryClaim : Prop :=
  ∀ base s sourceExtent stateExtent, Entry base s sourceExtent stateExtent → ∃ t,
    Serial base s t ∧
      (∀ event ∈ callTrace base s, ∀ access ∈ event.2, AccessWithin s sourceExtent stateExtent access) ∧
      (∀ a < 2^64, ¬Within (s.readReg64 .x2).toNat stateExtent a → byteView t.mem a = byteView s.mem a)

def TerminationClaim : Prop :=
  ∀ base s sourceExtent stateExtent, Entry base s sourceExtent stateExtent → ∃ t,
    Serial base s t ∧ StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
      t.pc = s.readReg64 .lr ∧ (callTrace base s).length ≤ 34 + 6 * (readJob s).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ base s sourceExtent stateExtent, Entry base s sourceExtent stateExtent →
    ∀ slots : List (List Peer), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, ∀ event ∈ callTrace base s, Spares w.1 event) →
    (∀ src dst count, (callPlan s).2 = some (src, dst, count) →
      Away src.toNat dst.toNat count.toNat (peerBytes slots.flatten)) →
    ∃ t, Scheduled base slots (callTrace base s) s t ∧ ABI s t ∧
      t.readReg64 .x0 = BitVec.ofNat 64 (expected s).1 ∧
      Shadow t.mem (peerOutcomeBytes s.mem slots.flatten (callPlan s).2)

def PublicTraceClaim : Prop :=
  ∀ base s t ns nt ms mt, Entry base s ns nt → Entry base t ms mt →
    readJob s = readJob t → s.readReg64 .x0 = t.readReg64 .x0 →
    s.readReg64 .x1 = t.readReg64 .x1 → s.readReg64 .x2 = t.readReg64 .x2 →
    ∃ a b, Serial base s a ∧ Serial base t b ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop :=
  ∀ base s sourceExtent stateExtent, Entry base s sourceExtent stateExtent → ∃ t,
    Serial base s t ∧ Result s t ∧ Rest t = Rest s

def timingSafe : Instr → Bool
  | .ldr .. | .str .. | .addSubImm .. | .addSubShift .. | .logicalShift ..
  | .bCond .. | .cbz .. | .moveWide .. | .b .. | .ret .. => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ base s sourceExtent stateExtent, Entry base s sourceExtent stateExtent → ∃ t,
    Serial base s t ∧ Rest t = Rest s ∧ (∀ a, t.mem.perm a = s.mem.perm a)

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

end Libp2p.Copy.ARM64
