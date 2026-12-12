import Requirements.QConnOfARM64
import Proofs.Baseline

namespace Libp2p.QConnOf.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def InState (s : State) (b : Lookup) (a : Addr) : Prop :=
  ∃ i < b.extent, a = stateAddr s i

def InInput (s : State) (a : Addr) : Prop :=
  ∃ i < argumentBytes, a = inputAddr s + BitVec.ofNat 64 i

def WriteAllowed (s : State) (_ : Lookup) (a : Addr) : Prop :=
  ∃ i : Fin 8, a = resultAddr s + BitVec.ofNat 64 i.val

def Protected (base : Addr) (s : State) (b : Lookup) (a : Addr) : Prop :=
  (∃ i : Fin (4 * words.length), a = base + BitVec.ofNat 64 i.val) ∨
  InState s b a ∨ InInput s a ∨ WriteAllowed s b a

def Run (base : Addr) (s : State) (b : Lookup) (final : State) : Prop :=
  Retires (program base) (callTrace base s b) s final

def ReferenceClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s b

def ABIClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
    final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    (∀ event ∈ callTrace base s b, ∀ direction p n, event.2 = some (direction, p, n) →
      ∀ i : Fin n, InState s b (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨ WriteAllowed s b (p + BitVec.ofNat 64 i.val)) ∧
    (∀ a, ¬ WriteAllowed s b a → final.mem.cells a = s.mem.cells a)

def TerminationClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ StepsN (program base) (path b).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (path b).length s other → other = final) ∧
    (∀ event ∈ callTrace base s b, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s b, Entry base s b →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s b).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s b w.1) →
    ∃ serial, Run base s b serial ∧ serial.mem = referenceMemory s b ∧ serial.readReg64 .x0 = 0 ∧
      Interleaves (program base) (callTrace base s b) s (applyStateWrites serial slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t b c, Entry base s b → Entry base t c →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 x1 = t.readReg64 x1 →
  resultAddr s = resultAddr t → b.stage = c.stage → b.offset = c.offset → b.mapOffset = c.mapOffset →
  ∃ sf tf, Run base s b sf ∧ Run base t c tf ∧ callTrace base s b = callTrace base t c

def DisclosureClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    final.readReg64 .x0 = 0 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .ldr .W32 .W32 false _ (.Offset _ _) | .ldr .W32 .W32 false _ (.RegOffset _ _ .UXTX 2)
  | .addSubShift .W64 _ _ _ _ .LSL 0 | .logicalShift .W32 .ORR _ _ _ .LSL 0
  | .bCond .CS _ | .bCond .EQ _ | .cbz .W32 false _ _ | .logicalImm .W64 .ANDS _ _ 1024
  | .moveWide .W64 .MOVZ _ _ 0 | .dataProc3 .W64 .MADD _ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s b, Entry base s b →
    ∃ final, Run base s b final ∧ StepsN (program base) (path b).length s final ∧
      (callTrace base s b).length = [9, 14, 20, 23, 26, 25][b.stage]!

def EffectsClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.QConnOf.ARM64
