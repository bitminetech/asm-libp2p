import Models.ByteEqualityARM64Contract
import Proofs.Baseline
import Models.VarintLengthARM64

namespace Libp2p.ByteEquality.ARM64

open Arm64 Discv5.Baseline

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

end Libp2p.ByteEquality.ARM64
