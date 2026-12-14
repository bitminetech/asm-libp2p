import Requirements.HashARM64
import Proofs.Baseline

namespace Libp2p.Hash.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def ReadAllowed (s : State) (b : List UInt8) (a : Addr) : Prop :=
  Span (s.readReg64 .x0) b.length a ∨ Span (s.readReg64 x1) 8 a

def WriteAllowed (s : State) (a : Addr) : Prop :=
  Span (s.readReg64 x2) 8 a

def Protected (base : Addr) (s : State) (b : List UInt8) (a : Addr) : Prop :=
  Span base (4 * words.length) a ∨ ReadAllowed s b a ∨ WriteAllowed s a

def Run (base : Addr) (s : State) (b : List UInt8) (final : State) : Prop :=
  Retires (program base) (callTrace base s b) s final

def ReferenceClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s b

def ABIClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
    final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5] →
      final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    (∀ event ∈ callTrace base s b, ∀ direction p n, event.2 = some (direction, p, n) →
      ∀ i : Fin n, if direction then WriteAllowed s (atByte p i.val)
        else ReadAllowed s b (atByte p i.val)) ∧
    (∀ a, ¬ WriteAllowed s a → final.mem.cells a = s.mem.cells a)

def TerminationClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ StepsN (program base) (callTrace base s b).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (callTrace base s b).length s other → other = final) ∧
    (∀ event ∈ callTrace base s b, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s b, Entry base s b →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s b).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s b w.1) →
    ∃ serial, Run base s b serial ∧ serial.mem = referenceMemory s b ∧ serial.readReg64 .x0 = 0 ∧
      Interleaves (program base) (callTrace base s b) s (applyStateWrites serial slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t b c, Entry base s b → Entry base t c →
  (∀ r ∈ [Reg.x0, x1, x2], s.readReg64 r = t.readReg64 r) →
  b.length = c.length →
  ∃ sf tf, Run base s b sf ∧ Run base t c tf ∧ callTrace base s b = callTrace base t c

def DisclosureClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    final.readReg64 .x0 = 0 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ 0) | .str .X64 _ (.Offset _ 0)
  | .ldr .W32 .B8 false _ (.PostIndex _ 1)
  | .moveWide .W64 .MOVZ _ _ _ | .moveWide .W64 .MOVK _ _ _
  | .logicalShift .W64 .EOR _ _ _ .LSL 0 | .dataProc3 .W64 .MADD _ _ _ .xzr
  | .cbz .W64 false _ _ | .addSubImm .W64 .SUB _ _ 1 false
  | .b _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s b, Entry base s b →
    ∃ final, Run base s b final ∧ StepsN (program base) (callTrace base s b).length s final ∧
      (callTrace base s b).length ≤ 11 + 6 * b.length

def EffectsClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.Hash.ARM64
