import Requirements.SendsPartialARM64

namespace Libp2p.SendsPartial.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.readReg64 .x0 = status ∧
    t.mem.read64 (outputAddr s) = (input s).outcome

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] →
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def AllowedData (s : State) (address : Addr) (write : Bool) : Prop :=
  Span (frame s) 64 address ∨ Span (outputAddr s) 8 address ∨
  write = false ∧ (Span (stateAddr s) (input s).bytes address ∨ Span (queryAddr s) 16 address)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧
    (∀ o ∈ fullTrace base s, ∀ a n w, (a, n, w) ∈ o.2 →
      ∀ i : Fin n, AllowedData s (a + BitVec.ofNat 64 i.val) w) ∧
    (∀ a, ¬ Span (frame s) 64 a → ¬ Span (outputAddr s) 8 a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s, e.1 ≠ s.readReg64 .lr) ∧
    (∀ u, Run base s u → u = t)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List PeerWrite), slots.length = (fullTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ t, Run base s t ∧ t.mem = finalMemory s ∧
      Interleaves base (fullTrace base s) slots s (applyStateWrites t slots.flatten) ∧
      (∀ a, Span (outputAddr s) 8 a →
        (applyStateWrites t slots.flatten).mem.cells a = t.mem.cells a)

def PublicAgreement (s t : State) : Prop :=
  stateAddr s = stateAddr t ∧ queryAddr s = queryAddr t ∧ outputAddr s = outputAddr t ∧
  s.sp = t.sp ∧ ((input s).enabled = 0 ↔ (input t).enabled = 0) ∧
  ((input s).enabled ≠ 0 →
    PartialFlags.negotiated (input s).capability = PartialFlags.negotiated (input t).capability ∧
    (input s).capabilityAddress = (input t).capabilityAddress) ∧
  ((input s).enabled ≠ 0 → PartialFlags.negotiated (input s).capability = true →
    (input s).subscriptionAddress = (input t).subscriptionAddress) ∧
  topicAddress s = topicAddress t

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t → PublicAgreement s t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ fullTrace base s = fullTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.mem = finalMemory s ∧ t.readReg64 .x0 = status ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .str .X64 _ _ | .ldr .W64 .X64 false _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .bitfield .W64 .UBFM _ _ 2 2 | .logicalShift .W64 .AND _ _ _ .LSR 1
  | .moveWide .W64 .MOVZ _ 0 0 | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  PartialFlags.ARM64.instructions.all PartialFlags.ARM64.timingSafe = true ∧
  TopicAt.ARM64.instructions.all TopicAt.ARM64.timingSafe = true ∧
  ∀ base s, Entry base s → ∃ t, Run base s t ∧ (fullTrace base s).length ≤ 51

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.trace = s.trace ∧ ambient t = ambient s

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

end Libp2p.SendsPartial.ARM64
