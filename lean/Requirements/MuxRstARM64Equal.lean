import Requirements.MuxRstARM64
import Proofs.Baseline

namespace Libp2p.MuxRst.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def InState (s : State) (a : Addr) : Prop :=
  ∃ i < queueBytes, a = stateAddr s i

def InInput (s : State) (a : Addr) : Prop :=
  ∃ i < inputBytes, a = inputAddr s i

def Protected (base : Addr) (s : State) (a : Addr) : Prop :=
  (∃ i : Fin (4 * words.length), a = base + BitVec.ofNat 64 i.val) ∨
  InState s a ∨ InInput s a

def WriteAllowed (s : State) (count : Word) (a : Addr) : Prop :=
  hasRoom count = true ∧
    ((∃ i : Fin 8, a = stateAddr s 0 + BitVec.ofNat 64 i.val) ∨
     (∃ i : Fin 4, a = slotAddr s count + BitVec.ofNat 64 i.val))

def Run (base : Addr) (s : State) (count : Word) (final : State) : Prop :=
  Retires (program base) (callTrace base s count) s final

def ReferenceClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s count reset

def ABIClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
    final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.mem = referenceMemory s count reset ∧
    (∀ event ∈ callTrace base s count, ∀ direction p n, event.2 = some (direction, p, n) →
      ∀ i : Fin n, InState s (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val)) ∧
    (∀ a, ¬ WriteAllowed s count a → final.mem.cells a = s.mem.cells a)

def TerminationClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ StepsN (program base) (path count).length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) (path count).length s other → other = final) ∧
    (∀ event ∈ callTrace base s count, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s count).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s count serial ∧ serial.mem = referenceMemory s count reset ∧ serial.readReg64 .x0 = 0 ∧
      Interleaves (program base) (callTrace base s count) s (applyStateWrites serial slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t count reset other,
  Entry base s count reset → Entry base t count other →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 x1 = t.readReg64 x1 →
  ∃ sf tf, Run base s count sf ∧ Run base t count tf ∧
    callTrace base s count = callTrace base t count

def DisclosureClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.mem = referenceMemory s count reset ∧
    final.readReg64 .x0 = 0 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .ldr .W32 .W32 false _ (.Offset _ _)
  | .str .X64 _ (.Offset _ _) | .str .W32 _ (.RegOffset _ _ .UXTX 2)
  | .addSubImm .W64 _ _ _ _ false | .bCond .CS 24
  | .moveWide .W64 .MOVZ .x0 0 0 | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s count reset, Entry base s count reset →
    ∃ final, Run base s count final ∧ StepsN (program base) (path count).length s final ∧
      (callTrace base s count).length = if hasRoom count then 10 else 5

def EffectsClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.MuxRst.ARM64
