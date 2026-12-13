import Requirements.GsProposalARM64
import Proofs.Baseline

namespace Libp2p.GsProposal.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Run (base : Addr) (s t : State) : Prop := Retires (program base) (callTrace base s) s t

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0#64 ∧ final.mem = referenceMemory s ∧
    final.mem.read64 (output s) = (result s).1 ∧ final.mem.read64 (output s + 8) = (result s).2

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 9#5, 10#5, 11#5, 12#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def AllowedAccess (base : Addr) (s : State) (address : Addr) (writing : Bool) : Prop :=
  if writing then Span (output s) outputBytes address else
    Span (config s) configExtent address ∨ Span (input s) 8 address ∨
      Span base 104 address

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ Span (output s) outputBytes a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    (∀ event ∈ callTrace base s, ∀ p n w, event.2 = some (p, n, w) →
      ∀ i : Fin n, AllowedAccess base s (p + BitVec.ofNat 64 i.val) w)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ StepsN (program base) 14 s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) 14 s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = 15 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = referenceMemory s ∧
      Interleaves (program base) (callTrace base s) s (applyStateWrites serial slots.flatten) ∧
      ∀ i : Fin outputBytes,
        let a := output s + BitVec.ofNat 64 i.val
        (applyStateWrites serial slots.flatten).mem.cells a = (referenceMemory s).cells a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  config s = config t → input s = input t → output s = output t →
  v12 s = v12 t → v13 s = v13 t → index s = index t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.readReg64 .x0 = 0#64 ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) | .str .X64 _ (.Offset _ _)
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .ADD _ _ _ .LSL 4
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 | .condSelect .W64 .CSEL _ _ _ .CS
  | .adr false _ _ | .moveWide .W64 .MOVZ _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s, Entry base s →
    ∃ final, Run base s final ∧ StepsN (program base) 14 s final

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.trace = s.trace ∧ ambient final = ambient s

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

end Libp2p.GsProposal.ARM64
