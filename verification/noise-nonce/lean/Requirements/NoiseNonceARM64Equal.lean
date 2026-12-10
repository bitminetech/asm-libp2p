import Models.NoiseNonceARM64
import Proofs.Baseline

namespace Libp2p.NoiseNonce.ARM64
open Arm64

structure Entry (base : BitVec 64) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = base
  readable : s.mem.canRead (s.readReg64 .x0) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  writableNext : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true
  codeExtent : base.toNat + 28 ≤ 2^64
  inputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2^64
  outputExtent : (s.readReg64 .x1).toNat + 16 ≤ 2^64
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  returnOutside : ∀ i : Fin 7, s.readReg64 .lr ≠ base + offset i
  separate : ∀ (i : Fin 8) (j : Fin 16),
    s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ s.readReg64 .x1 + BitVec.ofNat 64 j.val
  codeSeparate : CodeSeparate base (s.readReg64 .x1)

def observed (base : BitVec 64) (s : State) : List Event :=
  trace base (s.readReg64 .x0) (s.readReg64 .x1)

def Run (base : BitVec 64) (s final : State) : Prop :=
  Retires (program base) s (observed base s) final

def outcome (s final : State) : Vector UInt8 16 × UInt64 :=
  let p := s.readReg64 .x1
  (wordBytes (final.mem.read64 p) ++ wordBytes (final.mem.read64 (p + 8)),
    UInt64.ofBitVec (final.readReg64 .x0))

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  outcome s final = reference (UInt64.ofBitVec (counter s))

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
  ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (∀ event ∈ observed base s, event.2 = none ∨ event.2 = some (.read64 (s.readReg64 .x0)) ∨
      event.2 = some (.write64 (s.readReg64 .x1)) ∨ event.2 = some (.write64 (s.readReg64 .x1 + 8))) ∧
  (∀ a, (∀ k : Fin 16, a ≠ s.readReg64 .x1 + BitVec.ofNat 64 k.val) →
    final.mem.cells a = s.mem.cells a)

abbrev StepsN := Libp2p.VarintLength.ARM64.StepsN

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  StepsN (program base) 7 s final ∧
  (∀ other, StepsN (program base) 7 s other → other = final) ∧
  ∀ event ∈ observed base s, event.1 ≠ s.readReg64 .lr

def ConcurrencyClaim : Prop :=
  ∀ base s, Entry base s → ∃ final, Run base s final ∧
    ∀ (slots : List (List (BitVec 64 × BitVec 8))), slots.length = 8 →
      (∀ w ∈ slots.flatten, ∀ event ∈ observed base s, CodeApart w.1 event) →
      (∀ w ∈ slots.flatten, ∀ event ∈ observed base s, DataApart w.1 event) →
      Interleaves (program base) s (observed base s) (applyWrites final slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ observed base s = observed base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = writeOutput s ∧ outcome s final = reference (UInt64.ofBitVec (counter s))

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .moveWide .W64 .MOVZ _ _ _ | .bitfield .W64 .UBFM _ _ _ _ | .ret _ => true
  | _ => false

def TimingClaim : Prop := instructions.length = 7 ∧ instructions.all timingSafe = true

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧ ambient final = ambient s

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

end Libp2p.NoiseNonce.ARM64
