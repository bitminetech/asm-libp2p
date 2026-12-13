import Requirements.EventRoomARM64

namespace Libp2p.EventRoom.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (applyStateWrites ambient)


def Run (base : Addr) (s final : State) : Prop := Retires (program base) (callTrace base s) s final

def stepsFor (tag : Addr) : Nat :=
  if tag = 24 then 16 else if tag = 4 then 12
  else if tag = 21 then 14 else if tag = 6 then 13
  else if tag = 3 then 15 else if tag = 8 then 17 else 18

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.readReg64 .x0 = 0 ∧ final.mem = referenceMemory s ∧
    final.mem.read64 (outputAddress s) = result s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
    (∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5, 6#5, 7#5] → final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
    ambient final = ambient s

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InBytes a (outputAddress s) 8 → final.mem.cells a = s.mem.cells a) ∧
    (∀ a, final.mem.perm a = s.mem.perm a) ∧
    ∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, Authorized s (p + BitVec.ofNat 64 i.val)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
    (∀ other, Run base s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.readReg64 .lr) ∧ (callTrace base s).length ≤ 37

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s serial ∧ serial.mem = referenceMemory s ∧
      Interleaves (program base) (callTrace base s) s (applyStateWrites serial slots.flatten) ∧
      ∀ i : Fin 8,
        let a := outputAddress s + BitVec.ofNat 64 i.val
        (applyStateWrites serial slots.flatten).mem.cells a = (referenceMemory s).cells a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 →
  s.readReg64 .lr = t.readReg64 .lr →
  kind s = kind t → outputAddress s = outputAddress t →
  (kind s = 24 → quicAddress s = quicAddress t) →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.readReg64 .x0 = 0 ∧ ambient final = ambient s ∧ final.trace = s.trace

def TimingClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (callTrace base s).length =
      stepsFor (kind s)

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

end Libp2p.EventRoom.ARM64
