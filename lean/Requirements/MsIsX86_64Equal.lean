import Requirements.MsIsX86_64

namespace Libp2p.MsIs.X86_64

open X86
open ByteEquality.X86_64 (Access access)
open VarintLength.X86_64 (ambient applyStateWrites StateEq)

def Serial (base : Val) (s t : Cpu) : Prop := Run base (trace base s) s t

def Result (s t : Cpu) : Prop :=
  t.regs.rax = 0 ∧ t.mem.readSize .q s.regs.rcx = result s

def ABI (s t : Cpu) : Prop :=
  t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ Saved s t

def Frame (s t : Cpu) : Prop :=
  ∀ a, ¬ (frame s).Contains a → ¬ (resultRegion s).Contains a → t.mem.read a = s.mem.read a

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Result s t

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Frame s t ∧
  ∀ e ∈ trace base s, ∀ a ∈ access e, Granted s a

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧
  t.rip = returnAddress s ∧ (trace base s).length ≤ 1210

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (trace base s).length + 1 →
  (∀ w ∈ slots.flatten, CodeSafe base w.1 ∧ ∀ e ∈ trace base s, EventSafe e w.1) →
  ∃ t u, Serial base s t ∧ Result s t ∧ ABI s t ∧ Interleaves base s (trace base s) slots u ∧
    StateEq (applyStateWrites t slots.flatten) u

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  SamePublic s t → trace base s = trace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧
  Result s t ∧ Frame s t ∧ ambient t = ambient s

def fixedCost (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .bin .. | .lea .. | .jcc .. | .call .. | .ret => true
  | _ => false

def TimingClaim : Prop :=
  instructions.all fixedCost = true ∧
    ByteComparison.X86_64.instructions.all ByteComparison.X86_64.timingSafe = true ∧
    ByteEquality.X86_64.instructions.all ByteEquality.X86_64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ t, Serial base s t ∧
  t.ms = none ∧ ambient t = ambient s

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.MsIs.X86_64
