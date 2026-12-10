import Proofs.Baseline
import Proofs.VarintPutARM64Concurrency

namespace Libp2p.VarintPut.ARM64
open Arm64

/-- Public AAPCS64 entry conditions for the linked, integer-only leaf. -/
structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base
  readable : s.mem.canRead (s.readReg64 .x0) 8 = true
  writeFirst : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true
  writeSecond : s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true
  byteWritable : ∀ i, i ≤ 9 → s.mem.canWrite (s.readReg64 .x1 + 8 + BitVec.ofNat 64 i) 1 = true
  lengthWritable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  spAligned : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  returnOutside : ¬ InBuffer base 60 (s.readReg64 .lr)
  inputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2^64
  outputExtent : (s.readReg64 .x1).toNat + 24 ≤ 2^64
  codeExtent : base.toNat + 60 ≤ 2^64
  separate : ∀ a, InBuffer (s.readReg64 .x0) 8 a → ¬ InBuffer (s.readReg64 .x1) 24 a
  codeSeparate : ∀ i, i < 24 → ∀ j, j < 60 →
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def value (s : State) : UInt64 := UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))
def bytes (s : State) : List (BitVec 8) := (Libp2p.VarintPut.reference (value s)).map UInt8.toBitVec

def resultMemory (s : State) : Memory :=
  let out := s.readReg64 .x1
  let clear := (s.mem.write64 (out + 8) 0).write64 (out + 8 + 8#64) 0
  (clear.writeBytes (out + 8) (bytes s)).write64 out (BitVec.ofNat 64 (bytes s).length)

def payloadByte (s : State) (i : Nat) : BitVec 8 := ((bytes s)[i]?).getD 0

def trace (base : BitVec 64) (s : State) : List Access :=
  publicEvents base (s.readReg64 .x0) (s.readReg64 .x1) (value s).toBitVec

def Run (base : BitVec 64) (s final : State) : Prop :=
  Retires (program base) (trace base s) s final

def Output (s : State) (m : Memory) : Prop :=
  (∀ i, i < 8 → m.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i) =
    ((BitVec.ofNat 64 (bytes s).length) >>> (8 * i)).setWidth 8) ∧
  (∀ i, i < 16 → m.read8 (s.readReg64 .x1 + 8#64 + BitVec.ofNat 64 i) = payloadByte s i)

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.readReg64 .x0 = 0 ∧ Output s final.mem

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.sp = s.sp ∧ final.pc = s.readReg64 .lr ∧ final.status = s.status ∧ final.vregs = s.vregs ∧
  (∀ r, Reg.x0 ≠ r → Reg.x2 ≠ r → Reg.x3 ≠ r → final.readReg64 r = s.readReg64 r)

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  TraceFootprint base (fun a => InBuffer (s.readReg64 .x0) 8 a ∨ InBuffer (s.readReg64 .x1) 24 a)
    (trace base s) ∧
  final.mem = resultMemory s ∧
  ∀ a, ¬ InBuffer (s.readReg64 .x1) 24 a → final.mem.cells a = s.mem.cells a

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (trace base s).length ≤ 65 ∧ Runs (program base) (trace base s).length s final ∧
  (∀ other, Runs (program base) (trace base s).length s other → other = final) ∧
  final.pc = s.readReg64 .lr ∧ ∀ event ∈ trace base s, event.1 ≠ s.readReg64 .lr

def ConcurrencyClaim : Prop := ∀ base s, Entry base s → ∀ slots : List (List (BitVec 64 × BitVec 8)),
  slots.length = (trace base s).length →
  (∀ w ∈ slots.flatten, ¬ InBuffer base 60 w.1 ∧
    ¬ InBuffer (s.readReg64 .x0) 8 w.1 ∧ ¬ InBuffer (s.readReg64 .x1) 24 w.1) →
  ∃ final, FirstReturnSchedule (program base) (s.readReg64 .lr) (trace base s) s final ∧
    final.readReg64 .x0 = 0 ∧ Output s final.mem

/-- Instruction fetches, branch path, and data addresses depend only on the public
value and buffer addresses. Caller preparation, timing and result use are outside this leaf. -/
def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 → value s = value t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ trace base s = trace base t ∧
    ∀ i, i < 24 → sf.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i) =
      tf.mem.read8 (t.readReg64 .x1 + BitVec.ofNat 64 i)

def AmbientClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧ ambient final = ambient s

/-- The architectural timing model admits the fixed-width scalar ADD/SUB,
logical, bitfield, load, store and direct branch/return forms used here. -/
def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) => true
  | .stp .W64 _ _ (.Offset _ _) => true
  | .str .X64 _ (.Offset _ _) => true
  | .str .B8 _ (.PostIndex _ _) => true
  | .logicalImm .W64 .ORR _ _ _ => true
  | .moveWide .W64 .MOVZ _ _ _ => true
  | .addSubImm .W64 _ _ _ _ false => true
  | .addSubShift .W64 .SUB _ _ _ .LSL _ => true
  | .bCond .CC _ => true
  | .bitfield .W64 .UBFM _ _ _ _ => true
  | .b _ => true
  | .ret _ => true
  | _ => false

def TimingClaim : Prop := image.length = 15 ∧ instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧ (trace base s).length ≤ 65

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  Output s final.mem ∧ ambient final = ambient s ∧
  ∀ a, ¬ InBuffer (s.readReg64 .x1) 24 a → final.mem.cells a = s.mem.cells a

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := AmbientClaim

end Libp2p.VarintPut.ARM64
