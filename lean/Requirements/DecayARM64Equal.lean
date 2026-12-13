import Requirements.DecayARM64

namespace Libp2p.Decay.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (applyStateWrites)

def InWord (a base : Addr) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val

def Protected (base : Addr) (s : State) (a : Addr) : Prop :=
  (∃ i : Fin 44, a = base + BitVec.ofNat 64 i.val) ∨ InWord a (s.readReg64 .x0) ∨
    InWord a (s.readReg64 .x1) ∨ InWord a (s.readReg64 x2)

def Run (base : Addr) (s final : State) : Prop := Retires (program base) (callTrace base s) s final

def multiplyFlags (s : State) : BitVec 32 :=
  (fpMul fpFormat64 .RNE (counter s) (factor s)).2

def compareFlags (s : State) : BitVec 32 :=
  (fpCmp fpFormat64 false (fpAbs fpFormat64 (armProduct (counter s) (factor s))) (threshold s)).2

def accruedFlags (s : State) : BitVec 32 := (s.fpsr ||| multiplyFlags s) ||| compareFlags s

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s ∧
    final.mem.read64 (s.readReg64 .x0) = output s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ≠ 0 → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
    (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5] → final.readVReg128 i = s.readVReg128 i)

def Authorized (s : State) (a : Addr) : Prop :=
  InWord a (s.readReg64 .x0) ∨ InWord a (s.readReg64 .x1) ∨ InWord a (s.readReg64 x2)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InWord a (s.readReg64 .x0) → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    ∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, Authorized s (p + BitVec.ofNat 64 i.val)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    (∀ other, Run base s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr) ∧ (callTrace base s).length ≤ 11

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = referenceMemory s ∧
      Interleaves (program base) (callTrace base s) s (applyStateWrites serial slots.flatten) ∧
      ∀ i : Fin 8,
        let a := s.readReg64 .x0 + BitVec.ofNat 64 i.val
        (applyStateWrites serial slots.flatten).mem.cells a = (referenceMemory s).cells a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 x2 = t.readReg64 x2 → s.readReg64 .lr = t.readReg64 .lr →
  counter s = counter t → factor s = factor t → threshold s = threshold t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.readReg64 .x0 = 0 ∧ final.fpsr = accruedFlags s ∧ final.trace = s.trace

def TimingClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (callTrace base s).length =
      if below (armProduct (counter s) (factor s)) (threshold s) then 11 else 10

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.trace = s.trace ∧ final.fpsr = accruedFlags s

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

end Libp2p.Decay.ARM64
