import Requirements.QEvDropARM64
import Proofs.Baseline

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

def Run (base : Addr) (s : State) (records : Events) (accepted : Nat) (t : State) : Prop :=
  Retires base (trace base s records accepted) s t

def ReferenceClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ referenceMatch s t records accepted ∧
    accepts (remaining records accepted)

def ABIClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧
    (∀ e ∈ trace base s records accepted, ∀ access ∈ e.2, accessAllowed s records accepted access) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧ referenceMatch s t records accepted

def TerminationClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ t.pc = s.readReg64 .lr ∧
    (∀ e ∈ trace base s records accepted, e.1 ≠ s.readReg64 .lr) ∧
    (∀ other, Run base s records accepted other → other = t) ∧
    (trace base s records accepted).length ≤ 61 + 7 * records.length + 6 * retainedCount records accepted

def PeerSafe (base : Addr) (s : State) (address : Addr) : Prop :=
  ¬ Span base 124 address ∧ ¬ Span (callee base) 184 address ∧
  ¬ Span (frame s) 80 address ∧ ¬ Span (inputAddress s) 8 address ∧
  ¬ Span (stateAddress s) (partOffset + capacity) address

def ConcurrencyClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∀ slots : List (List PeerWrite),
    slots.length = (trace base s records accepted).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ PeerSafe base s w.1) →
    ∃ t, Run base s records accepted t ∧ referenceMatch s t records accepted ∧
      Interleaves base s (trace base s records accepted) slots (applyStateWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t records others accepted,
  Entry base s records accepted → Entry base t others accepted →
  stateAddress s = stateAddress t → inputAddress s = inputAddress t → s.sp = t.sp →
  records.map List.length = others.map List.length →
  ∃ sf tf, Run base s records accepted sf ∧ Run base t others accepted tf ∧
    trace base s records accepted = trace base t others accepted

def DisclosureClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ referenceMatch s t records accepted ∧
    ambient t = ambient s

def timingSafe : Instr → Bool
  | .ldr .. | .str .. | .ldp .. | .stp .. | .addSubImm .. | .addSubShift ..
  | .logicalShift .. | .bCond .. | .cbz .. | .moveWide .. | .b .. | .bl .. | .ret .. => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  Copy.ARM64.instructions.all Copy.ARM64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s records accepted, Entry base s records accepted →
  ∃ t, Run base s records accepted t ∧ t.trace = s.trace ∧ ambient t = ambient s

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

end Libp2p.QEvDrop.ARM64
