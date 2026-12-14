import Requirements.GossipInReadyARM64

namespace Libp2p.GossipInReady.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.readReg64 .x0 = status ∧
    t.mem.read64 (input s).inboundAddress = (input s).streamIndex ∧
    t.mem.read64 (input s).flagsAddress = resetNegotiation ((input s).read (input s).flagsAddress)

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 9#5, 10#5] →
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def AllowedData (s : State) (address : Addr) (write : Bool) : Prop :=
  Span (frame s) 64 address ∨ Span (input s).inboundAddress 8 address ∨ Span (input s).flagsAddress 8 address ∨
  write = false ∧ (Span (stateAddr s) (input s).bytes address ∨ Span (queryAddr s) 8 address)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧
    (∀ o ∈ fullTrace base s, ∀ a n w, (a, n, w) ∈ o.2 →
      ∀ i : Fin n, AllowedData s (a + BitVec.ofNat 64 i.val) w) ∧
    (∀ a, ¬ Span (frame s) 64 a → ¬ Span (input s).inboundAddress 8 a →
      ¬ Span (input s).flagsAddress 8 a → t.mem.cells a = s.mem.cells a) ∧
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
      (∀ a, (Span (input s).inboundAddress 8 a ∨ Span (input s).flagsAddress 8 a) →
        (applyStateWrites t slots.flatten).mem.cells a = t.mem.cells a)

def PublicAgreement (s t : State) : Prop :=
  stateAddr s = stateAddr t ∧ queryAddr s = queryAddr t ∧ s.sp = t.sp ∧
  (input s).streamOffset = (input t).streamOffset ∧ (input s).peerOffset = (input t).peerOffset

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t → PublicAgreement s t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ fullTrace base s = fullTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.mem = finalMemory s ∧ t.readReg64 .x0 = status ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .str .X64 _ _ | .ldr .W64 .X64 false _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubShift .W64 .ADD _ _ _ .LSL 0
  | .logicalImm .W64 .AND _ _ 0xffffffffffffff8f
  | .moveWide .W64 .MOVZ _ 0 0 | .bl _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  StreamIndex.ARM64.instructions.all StreamIndex.ARM64.timingSafe = true ∧
  PeerAt.ARM64.instructions.all PeerAt.ARM64.timingSafe = true ∧
  ∀ base s, Entry base s → ∃ t, Run base s t ∧ (fullTrace base s).length ≤ 42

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

end Libp2p.GossipInReady.ARM64
