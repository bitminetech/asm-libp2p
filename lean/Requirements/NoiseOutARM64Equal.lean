import Requirements.NoiseOutARM64

namespace Libp2p.NoiseOut.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (applyStateWrites ambient)

def Run (base : Word) (s t : State) : Prop :=
  Retires (program base) (callTrace base s) s t

def writeFootprint (s : State) (address : Word) : Prop :=
  span (s.readReg64 .x0 + 152) 8 address ∨ span (s.readReg64 .x0 + 1624) 8 address ∨
    span (s.readReg64 .x2) 8 address

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = expectedStatus s ∧ final.mem = expectedMemory s ∧
    (fits s = false → final.mem = s.mem) ∧
    (fits s = true → final.mem.read64 (s.readReg64 .x2) = used s)

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5] → final.regs.read i = s.regs.read i) ∧
    ambient final = ambient s

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ writeFootprint s a → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    ∀ event ∈ callTrace base s, ∀ write p n, event.2 = some (write, p, n) →
      ∀ j : Fin n, Protected base s (p + BitVec.ofNat 64 j.val)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    (∀ other, Run base s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr) ∧ (callTrace base s).length ≤ 15

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Word × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = expectedMemory s ∧
      Interleaves (program base) (Protected base s) (callTrace base s) s
        (applyStateWrites serial slots.flatten) ∧
      ∀ a, Protected base s a →
        (applyStateWrites serial slots.flatten).mem.cells a = (expectedMemory s).cells a

/-- Only the caller's public pointer values, requested length, and connection
occupancy and transport mode may select the control path. -/
def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .x2 = t.readReg64 .x2 → s.readReg64 .lr = t.readReg64 .lr →
  used s = used t → wanted s = wanted t → transport s = transport t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = expectedMemory s ∧
    final.readReg64 .x0 = expectedStatus s ∧ ambient final = ambient s ∧ final.trace = s.trace

def TimingClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (callTrace base s).length = (if fits s then if transport s then 14 else 15 else 8)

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

end Libp2p.NoiseOut.ARM64
