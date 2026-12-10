import Models.YamuxHeaderARM64Trace
import Proofs.Baseline
import Reference.YamuxHeader

namespace Libp2p.YamuxHeader.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN)

/-- The caller establishes the extents, alignment, ownership and return
    boundary. The loader establishes the executable image and placement.
    The output is exclusively borrowed. Input extents may overlap. The
    leaf borrows no stack bytes and starts no operations that outlive it. -/
structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  codeExtent : base.toNat + 56 ≤ 2^64
  readable : ∀ r ∈ [.x0, .x1, .x2, .x3], s.mem.canRead (s.readReg64 r) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x4) 12 = true
  inputAligned : ∀ r ∈ [.x0, .x1, .x2, .x3], (s.readReg64 r).toNat % 8 = 0
  outputAligned : (s.readReg64 .x4).toNat % 8 = 0
  inputExtent : ∀ r ∈ [.x0, .x1, .x2, .x3], (s.readReg64 r).toNat + 8 ≤ 2^64
  outputExtent : (s.readReg64 .x4).toNat + 12 ≤ 2^64
  inputSeparate : ∀ r ∈ [.x0, .x1, .x2, .x3], ∀ (i : Fin 8) (j : Fin 12),
    s.readReg64 r + BitVec.ofNat 64 i.val ≠ s.readReg64 .x4 + BitVec.ofNat 64 j.val
  codeSeparate : ∀ (i : Fin 12) (j : Fin 56),
    s.readReg64 .x4 + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 j.val
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  returnOutside : ∀ i : Fin 14, s.readReg64 .lr ≠ base + BitVec.ofNat 64 (4 * i.val)

def outputBytes (s : State) : List (BitVec 8) :=
  (fromWords (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x1)))
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x2)))
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x3)))).map UInt8.toBitVec

def referenceMemory (s : State) : Memory :=
  s.mem.writeBytes (s.readReg64 .x4) (outputBytes s)

def Run (base : BitVec 64) (s final : State) : Prop :=
  ObservedRetires (program base) (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (outputBytes s).length = 12 ∧ final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
  final.pstate = s.pstate ∧
  ∀ i : BitVec 5, i ≠ 0 → i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 12 →
    final.regs.read i = s.regs.read i

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (∀ a, (∀ i : Fin 12, a ≠ s.readReg64 .x4 + BitVec.ofNat 64 i.val) →
    final.mem.cells a = s.mem.cells a) ∧
  (∀ a, final.mem.perm a = s.mem.perm a) ∧
  ∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
    (∃ r ∈ [.x0, .x1, .x2, .x3], p = s.readReg64 r ∧ n = 8) ∨
    (∃ offset : Nat, p = s.readReg64 .x4 + BitVec.ofNat 64 offset ∧ offset + n ≤ 12)

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  StepsN (program base) 14 s final ∧ (∀ other, StepsN (program base) 14 s other → other = final) ∧
  (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr) ∧ final.pc = s.readReg64 .lr

/-- Peer byte stores can occur at each gap or boundary, in schedule order.
    The peer owns those bytes and shares no writable footprint with this call. -/
def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ (slots : List (List (BitVec 64 × BitVec 8))), slots.length = 15 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) →
    (∀ w ∈ slots.flatten, ∀ i, i < 56 → base + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ r ∈ [.x0, .x1, .x2, .x3], ∀ i, i < 8 →
      s.readReg64 r + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ i, i < 12 → s.readReg64 .x4 + BitVec.ofNat 64 i ≠ w.1) →
    ∃ final, Interleaves (program base) (callTrace base s) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ ∀ i, i < 12 →
        final.mem.cells (s.readReg64 .x4 + BitVec.ofNat 64 i) =
          (referenceMemory s).cells (s.readReg64 .x4 + BitVec.ofNat 64 i)

/-- Buffer addresses, code identity and return address are public. The caller
    owns preparation, invocation timing and handling of the returned bytes. -/
def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  (∀ r ∈ [.x0, .x1, .x2, .x3, .x4], s.readReg64 r = t.readReg64 r) →
  s.readReg64 .lr = t.readReg64 .lr →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

/-- The output reveals only the reference bytes and constant success status.
    The ambient frame is the complete ISA state with normal scalar call
    results, PC, flags and memory removed. -/
def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = referenceMemory s ∧ final.readReg64 .x0 = 0 ∧
  Libp2p.VarintLength.ARM64.ambient final = Libp2p.VarintLength.ARM64.ambient s

def TimingClaim : Prop := words.length = 14 ∧ instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧ StepsN (program base) 14 s final

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.trace = s.trace ∧
  Libp2p.VarintLength.ARM64.ambient final = Libp2p.VarintLength.ARM64.ambient s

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

end Libp2p.YamuxHeader.ARM64
