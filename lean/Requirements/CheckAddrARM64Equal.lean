import Requirements.CheckAddrARM64
import Proofs.Baseline

namespace Libp2p.CheckAddr.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (StepsN ambient applyStateWrites)

def Protected (base : BitVec 64) (s : State) (a : BitVec 64) : Prop :=
  (∃ i : Fin 40, a = base + BitVec.ofNat 64 i.val) ∨ InAddress s a

def Run (base : BitVec 64) (s final : State) : Prop :=
  Retires (program base) (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = referenceStatus s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    final.sp = s.sp ∧ final.status = s.status ∧
    ∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = s.mem ∧
    (∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, InAddress s (p + BitVec.ofNat 64 i.val))

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ StepsN (program base) path.length s final ∧
    final.pc = s.readReg64 .lr ∧
    (∀ other, StepsN (program base) path.length s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = s.mem ∧ serial.readReg64 .x0 = referenceStatus s ∧
      Interleaves (program base) (callTrace base s) s (applyStateWrites serial slots.flatten)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 →
  s.readReg64 .lr = t.readReg64 .lr →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = s.mem ∧
    final.readReg64 .x0 = referenceStatus s ∧ ambient final = ambient s

def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _)
  | .logicalImm .W64 .AND _ _ _ | .logicalImm .W64 .EOR _ _ _
  | .bitfield .W64 .UBFM _ _ _ _ | .logicalShift .W64 .ORR _ _ _ .LSL 0
  | .addSubImm .W64 .SUBS .xzr _ 0 false
  | .condSelect .W64 .CSINC _ .xzr .xzr .EQ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s →
    ∃ final, Run base s final ∧ StepsN (program base) path.length s final ∧
      (callTrace base s).length = 10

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

end Libp2p.CheckAddr.ARM64
