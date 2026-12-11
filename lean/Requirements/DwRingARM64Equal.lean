import Requirements.DwRingARM64
import Proofs.Baseline

namespace Libp2p.DwRing.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Protected (base : BitVec 64) (s : State) (a : BitVec 64) : Prop :=
  (∃ i : Fin 36, a = base + BitVec.ofNat 64 i.val) ∨
    InInput a (s.readReg64 .x1) ∨ InWord a (s.readReg64 x2) ∨ InState s a

def Run (base : BitVec 64) (s final : State) : Prop :=
  Retires (program base) (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧ final.mem = referenceMemory s ∧
    (final.mem.read64 (s.readReg64 x2)).toNat = ringOffset (tableStart s).toNat (ringSlots s).toNat (peerIndex s).toNat ∧
    (final.mem.read64 (s.readReg64 x2)).toNat + (ringSlots s).toNat * recordSize ≤ stateSize s ∧
    (final.mem.read64 (s.readReg64 x2)).toNat % 8 = 0 ∧
    (s.readReg64 .x0).toNat + (final.mem.read64 (s.readReg64 x2)).toNat < 2^64

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InWord a (s.readReg64 x2) → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, InWord (p + BitVec.ofNat 64 i.val) (s.readReg64 x2) ∨
        InInput (p + BitVec.ofNat 64 i.val) (s.readReg64 .x1) ∨ InState s (p + BitVec.ofNat 64 i.val))

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ StepsN (program base) path.length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) path.length s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = referenceMemory s ∧
      Interleaves (program base) (callTrace base s) s (applyStateWrites serial slots.flatten) ∧
      ∀ i : Fin 8,
        let a := s.readReg64 x2 + BitVec.ofNat 64 i.val
        (applyStateWrites serial slots.flatten).mem.cells a = (referenceMemory s).cells a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .lr = t.readReg64 .lr → s.readReg64 x2 = t.readReg64 x2 →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.readReg64 .x0 = 0#64 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .dataProc3 .W64 .MADD _ _ _ _ | .addSubShift .W64 .ADD _ _ _ .LSL 1
  | .addSubShift .W64 .ADD _ _ _ .LSL 4
  | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s →
    ∃ final, Run base s final ∧ StepsN (program base) path.length s final ∧
      (callTrace base s).length = 9

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.trace = s.trace ∧ ambient final = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image (words)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.DwRing.ARM64
