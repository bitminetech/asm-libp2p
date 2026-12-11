import Requirements.SeenArgsARM64
import Proofs.Baseline

namespace Libp2p.SeenArgs.ARM64
open Arm64

def Run (base : Address) (s t : State) : Prop := FetchedTrace base (callTrace base s) s t

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.mem = resultMemory s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.pstate = s.pstate ∧
    t.readReg64 .x0 = 0#64 ∧
    ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 5#5 →
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ (∀ a, ¬ OutputByte s a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a) ∧
    ∀ event ∈ callTrace base s, ∀ access, event.2 = some access → ∀ i < access.size,
      let a := access.address + BitVec.ofNat 64 i
      if access.writes then OutputByte s a
      else Span (s.readReg64 .x0) (stateBytes s) a

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ StepsUntil (program base) (fun u => u.pc = s.readReg64 .lr) s t

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List PeerWrite), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧
      CodeApart w.1 (callTrace base s) ∧ DataApart w.1 (callTrace base s)) →
    ∃ t, Run base s t ∧ t.mem = resultMemory s ∧
      Interleaves base (callTrace base s) s (applyWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ base s u,
  Entry base s → Entry base u →
  s.readReg64 .x0 = u.readReg64 .x0 → (∀ i, output s i = output u i) →
  ∃ t v, Run base s t ∧ Run base u v ∧ callTrace base s = callTrace base u

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.mem = resultMemory s ∧ t.readReg64 .x0 = 0#64 ∧ t.pstate = s.pstate

def TimingClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ (callTrace base s).length = 11

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.trace = s.trace ∧ t.status = s.status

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

end Libp2p.SeenArgs.ARM64
