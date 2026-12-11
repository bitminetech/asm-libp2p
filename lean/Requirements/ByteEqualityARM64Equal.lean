import Models.ByteEqualityARM64Contract
import Proofs.Baseline
import Models.VarintLengthARM64
import Models.CopyARM64Contract

namespace Libp2p.ByteEquality.ARM64

open Arm64 Discv5.Baseline
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites)
open Libp2p.Copy.ARM64 (Peer Spares)

def jobRegion (s : State) : Region := ⟨s.readReg64 .x0, 40⟩
def leftRegion (s : State) : Region := ⟨s.readReg64 .x1, (descriptor s).leftExtent.toNat⟩
def rightRegion (s : State) : Region := ⟨s.readReg64 .x2, (descriptor s).rightExtent.toNat⟩
def resultRegion (s : State) : Region := ⟨s.readReg64 .x3, 8⟩

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = pcAt base 0
  live : s.status = .Running
  image : ImageLoaded base s.mem
  returnOutside : ∀ i : Site, s.readReg64 .lr ≠ pcAt base i
  stackAlign : s.sp.toNat % 16 = 0
  jobAlign : (s.readReg64 .x0).toNat % 8 = 0
  leftAlign : (s.readReg64 .x1).toNat % 8 = 0
  rightAlign : (s.readReg64 .x2).toNat % 8 = 0
  outputAlign : (s.readReg64 .x3).toNat % 8 = 0
  jobFit : (jobRegion s).Valid
  leftFit : (leftRegion s).Valid
  rightFit : (rightRegion s).Valid
  outputFit : (resultRegion s).Valid
  outputApartJob : (resultRegion s).Disjoint (jobRegion s)
  outputApartLeft : (resultRegion s).Disjoint (leftRegion s)
  outputApartRight : (resultRegion s).Disjoint (rightRegion s)
  outputApartImage : OutputSeparated base (s.readReg64 .x3)
  jobRead : jobReadable s
  leftRead : ∀ i < (leftRegion s).size,
    s.mem.canRead (s.readReg64 .x1 + BitVec.ofNat 64 i) 1 = true
  rightRead : ∀ i < (rightRegion s).size,
    s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 i) 1 = true
  outputWrite : s.mem.canWrite (s.readReg64 .x3) 8 = true

def snapshot (mem : Memory) (span : Region) : ByteArray :=
  ⟨Array.ofFn fun i : Fin span.size => UInt8.ofBitVec (byteAt mem span.base i.val)⟩

theorem snapshot_size (mem : Memory) (span : Region) : (snapshot mem span).size = span.size := by
  simp [snapshot, ByteArray.size]

def outcome (s : State) : Option Bool :=
  evaluate (descriptor s).toJob (snapshot s.mem (leftRegion s)) (snapshot s.mem (rightRegion s))
    (snapshot_size _ _) (snapshot_size _ _)

def resultValue (same : Bool) : Address := if same then 1 else 0

def resultMemory (s : State) : Memory :=
  match outcome s with
  | none => s.mem
  | some same => s.mem.write64 (s.readReg64 .x3) (resultValue same)

def expectedStatus (s : State) : Address := if (outcome s).isSome then 0 else 1

def Serial (base : Address) (s t : State) : Prop :=
  Run base (callSites (descriptor s)) (trace base s) s t

def PublicTraceClaim : Prop :=
  ∀ (base : Address) (s t : State), Entry base s → Entry base t →
    descriptor s = descriptor t →
    s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
    s.readReg64 .x2 = t.readReg64 .x2 → s.readReg64 .x3 = t.readReg64 .x3 →
    trace base s = trace base t

def AccessFits (r : Region) (a : DataAccess) : Prop :=
  ∀ i < a.count, a.address.toNat + i < 2 ^ 64 ∧
    r.base.toNat ≤ a.address.toNat + i ∧ a.address.toNat + i < r.base.toNat + r.size

def InBounds (s : State) (a : DataAccess) : Prop :=
  if a.write then AccessFits (resultRegion s) a
  else AccessFits (jobRegion s) a ∨ AccessFits (leftRegion s) a ∨ AccessFits (rightRegion s) a

inductive Scheduled (base : Address) :
    List (List Peer) → List Site → List Event → State → State → Prop where
  | done (s : State) (last : List Peer) :
      Scheduled base [last] [] [] s (applyStateWrites s last)
  | cpu (first : List Peer) {s t final : State} {i : Site} {sites events later} :
      StepAt base i (applyStateWrites s first) t →
      Scheduled base later sites events t final →
      Scheduled base (first :: later) (i :: sites)
        (((applyStateWrites s first).pc, accessAt (applyStateWrites s first) i) :: events) s final

def Preserves (s t : State) : Prop :=
  ambient (t.setStatus .Running) = ambient (s.setStatus .Running) ∧ ∀ r : BitVec 5, 10 ≤ r.toNat → t.regs.read r = s.regs.read r

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ Preserves s t

def ReferenceClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    t.mem = resultMemory s ∧ t.readReg64 .x0 = expectedStatus s

def ABIClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    (∀ event ∈ trace base s, ∀ access ∈ event.2, InBounds s access) ∧
    (∀ a, ¬ (resultRegion s).Contains a → t.mem.read8 a = s.mem.read8 a)

def TerminationClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
    t.pc = s.readReg64 .lr ∧ (trace base s).length ≤ 28 + 7 * (descriptor s).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ base s, Entry base s → ∀ slots : List (List Peer),
    slots.length = (trace base s).length + 1 →
    (∀ w ∈ slots.flatten, ∀ e ∈ trace base s, Spares w.1 e) →
    ∃ t, Serial base s t ∧ ABI s t ∧ t.mem = resultMemory s ∧
      t.readReg64 .x0 = expectedStatus s ∧ Scheduled base slots (callSites (descriptor s))
        (trace base s) s (applyStateWrites t slots.flatten)

def DisclosureClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Preserves s t ∧
    t.mem = resultMemory s ∧ t.readReg64 .x0 = expectedStatus s ∧
    ((descriptor s).toJob.Valid → t.readReg64 x7 = 0#64 ∧ t.readReg64 x8 = 0#64 ∧
      t.readReg64 x9 = 0#64 ∧ t.pstate = (AddWithCarry64 0 (~~~(0#64)) true).2)

def timingSafe : Instr → Bool
  | .ldp .. | .ldr .. | .str .. | .addSubImm .. | .addSubShift .. | .logicalShift ..
  | .bCond .. | .cbz .. | .moveWide .. | .condSelect .. | .b .. | .ret .. => true
  | _ => false

def EffectsClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Preserves s t ∧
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
  timing := instructions.all timingSafe = true ∧ TerminationClaim
  effects := EffectsClaim

end Libp2p.ByteEquality.ARM64
