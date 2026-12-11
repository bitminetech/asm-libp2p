import Proofs.Baseline
import Models.ZeroARM64Contract

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.Copy.ARM64 (Peer Spares)
open Libp2p.VarintLength.ARM64 (applyStateWrites)
open Discv5.Baseline (Region)

def descriptorRegion (s : State) : Region := ⟨s.readReg64 .x0, 24⟩

def stateRegion (s : State) (extent : Nat) : Region := ⟨s.readReg64 .x1, extent⟩

structure Entry (base : Address) (s : State) (extent : Nat) : Prop where
  pc : s.pc = pcAt base 0
  image : ImageLoaded base s.mem
  live : s.status = .Running
  returnOutside : ∀ i : Site, s.readReg64 .lr ≠ pcAt base i
  stackAlign : s.sp.toNat % 16 = 0
  descriptorAlign : (s.readReg64 .x0).toNat % 8 = 0
  stateAlign : (s.readReg64 .x1).toNat % 8 = 0
  descriptorFit : (descriptorRegion s).Valid
  stateFit : (stateRegion s extent).Valid
  separate : (descriptorRegion s).Disjoint (stateRegion s extent)
  distinct : s.readReg64 .x0 ≠ s.readReg64 .x1
  matchExtent : (descriptor s).extent.toNat = extent
  descriptorRead : readable s
  stateWrite : valid (descriptor s) = true → writable base s

def bytes (m : Arm64.Memory) : Zero.Memory :=
  fun a => UInt8.ofNat (m.read8 (BitVec.ofNat 64 a)).toNat

def expected (s : State) : Nat × Zero.Memory :=
  reference (bytes s.mem) (s.readReg64 .x1).toNat (descriptor s).toJob

def trace (base : Address) (s : State) : List Event := events base (callTrace (descriptor s)) s

def Serial (base : Address) (s t : State) : Prop :=
  Observed base (callTrace (descriptor s)) (trace base s) s t

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ Preserves s t

def Result (s t : State) : Prop :=
  (t.readReg64 .x0).toNat = (expected s).1 ∧ Shadow t.mem (expected s).2

def InBounds (s : State) (extent : Nat) (access : DataAccess) : Prop :=
  ∀ i < access.count, access.address.toNat + i < 2^64 ∧
    let region := if access.write then stateRegion s extent else descriptorRegion s
    region.base.toNat ≤ access.address.toNat + i ∧
      access.address.toNat + i < region.base.toNat + region.size

def PeerBytes (initial : Zero.Memory) (writes : List Peer) : Zero.Memory :=
  writes.foldl (fun m w a => if a = w.1.toNat then UInt8.ofBitVec w.2 else m a) initial

def ReferenceClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧ Result s t ∧
    (valid (descriptor s) = false → t.mem = s.mem)

def ABIClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧
    (∀ event ∈ trace base s, ∀ access ∈ event.2, InBounds s extent access) ∧
    (∀ a < 2^64, a < (s.readReg64 .x1).toNat ∨ extent ≤ a - (s.readReg64 .x1).toNat →
      bytes t.mem a = bytes s.mem a)

def TerminationClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧
    StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t ∧
    t.pc = s.readReg64 .lr ∧ (trace base s).length ≤ 16 + 6 * (descriptor s).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ base s extent, Entry base s extent →
    ∀ slots : List (List Peer), slots.length = (trace base s).length + 1 →
      (∀ w ∈ slots.flatten, ∀ event ∈ trace base s, Spares w.1 event) →
      ∃ t, Scheduled base slots (callTrace (descriptor s)) (trace base s) s t ∧ ABI s t ∧
        (t.readReg64 .x0).toNat = (expected s).1 ∧
        Shadow t.mem (PeerBytes (expected s).2 slots.flatten)

def PublicTraceClaim : Prop :=
  ∀ base s t n m, Entry base s n → Entry base t m →
    descriptor s = descriptor t → s.readReg64 .x0 = t.readReg64 .x0 →
    s.readReg64 .x1 = t.readReg64 .x1 → trace base s = trace base t

def DisclosureClaim : Prop :=
  ∀ base s extent, Entry base s extent →
    ∃ t, Serial base s t ∧ Result s t ∧ Rest t = Rest s

def timingSafe : Instr → Bool
  | .ldr .. | .str .. | .addSubImm .. | .addSubShift .. | .logicalImm ..
  | .bCond .. | .cbz .. | .moveWide .. | .b .. | .ret .. => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ base s extent, Entry base s extent → ∃ t, Serial base s t ∧
    Rest t = Rest s ∧ (∀ a, t.mem.perm a = s.mem.perm a)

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

end Libp2p.Zero.ARM64
