import Requirements.FanoutClearTopicARM64

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

def Run (base : Addr) (s t : State) : Prop := Retires base (fullTrace base s) s t

def expectedMemory (s : State) : Memory :=
  ((input s).updates (input s).peers).foldl (fun m (p,v) => m.write64 p v) s.mem

def DataAt (s : State) (n : Nat) (a : Addr) (write : Bool) : Prop :=
  Span (frame s) 80 a ∨
  (write = false ∧ (Span (input s).state (input s).bytes a ∨ Span (input s).query 16 a)) ∨
  (n < (input s).peers ∧
    (Span ((input s).flagsAddress n) 8 a ∨ Span (input s).countAddress 8 a))

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.readReg64 .x0 = status ∧
    t.mem.read64 (input s).countAddress = 0 ∧
    ∀ a, ¬ Span (frame s) 80 a → t.mem.cells a = (expectedMemory s).cells a

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    (∀ i : BitVec 5, i ∉ [0,1,2,3,4,9] →
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i))

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧
    (∀ o ∈ fullTrace base s, ∀ a n w, (a,n,w) ∈ o.2 →
      ∀ j : Fin n, ∃ peer, DataAt s peer (a + BitVec.ofNat 64 j.val) w) ∧
    (∀ a, ¬ Span (frame s) 80 a →
      (∀ w ∈ (input s).updates (input s).peers, ¬ Span w.1 8 a) → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.pc = s.readReg64 .lr ∧
    (∀ e ∈ fullTrace base s, e.1 ≠ s.readReg64 .lr) ∧
    (∀ u, Run base s u → u = t)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List PeerWrite), slots.length = (fullTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true ∧ ¬ Protected base s w.1) →
    ∃ t, Run base s t ∧
      Interleaves base (fullTrace base s) slots s (applyStateWrites t slots.flatten) ∧
      (∀ a, Protected base s a → (applyStateWrites t slots.flatten).mem.cells a = t.mem.cells a)

def PublicAgreement (s t : State) : Prop :=
  (input s).state = (input t).state ∧ (input s).query = (input t).query ∧ s.sp = t.sp ∧
  (input s).peers = (input t).peers ∧ (input s).countAddress = (input t).countAddress ∧
  (∀ n < (input s).peers, (input s).flagsAddress n = (input t).flagsAddress n ∧
    member ((input s).flags n) = member ((input t).flags n))

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t → PublicAgreement s t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ fullTrace base s = fullTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ (∀ a, ¬ Span (frame s) 80 a → t.mem.cells a = (expectedMemory s).cells a) ∧
    t.readReg64 .x0 = status ∧ ambient t = ambient s

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 _ _ _ _ | .str .X64 _ _ | .ldr .W64 .X64 false _ _
  | .addSubImm .W64 .ADD _ _ _ false | .addSubImm .W64 .SUB _ _ _ false
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 | .addSubShift .W64 .SUBS _ _ _ .LSL 0
  | .moveWide .W64 .MOVZ _ 0 0 | .bl _ | .b _ | .bCond .CS _ | .bCond .EQ _
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .logicalImm .W64 .AND _ _ _
  | .logicalImm .W64 .ANDS _ _ _ | .ret .lr => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  PeerTopicAt.ARM64.instructions.all PeerTopicAt.ARM64.timingSafe = true ∧
  ∀ base s, Entry base s → ∃ t, Run base s t ∧ (fullTrace base s).length ≤ 16 + 29*(input s).peers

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

end Libp2p.FanoutClearTopic.ARM64
