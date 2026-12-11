import Proofs.ByteComparisonX86_64Effects

namespace Libp2p.ByteComparison.X86_64

open X86
open VarintPut.X86_64 (applyStateWrites StateEq)
open ByteEquality.X86_64 (Peer Spares descriptor access)
open VarintLength.X86_64 (ambient)

def Serial (base : Val) (s t : Cpu) : Prop :=
  FirstReturn base (returnAddress s) (trace base s) s t

def Result (base : Val) (s t : Cpu) : Prop :=
  t.mem = resultMemory base s (outcome s) (callsLeaf s) ∧ t.regs.rax = statusWord (outcome s)

def ReferenceClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ Result base s t

def ABIClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t

def MemoryClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧
    (∀ e ∈ trace base s, ∀ a ∈ access e, InBounds s a) ∧
    (∀ a, ¬ (frameArea s).Contains a → ¬ (ByteEquality.X86_64.resultRegion s).Contains a →
      t.mem.read a = s.mem.read a)

def TerminationClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ t.rip = returnAddress s ∧
    (trace base s).length ≤ 37 + 9 * (descriptor s).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ base s, Entry base s → ∀ slots : List (List Peer), slots.length = (trace base s).length + 1 →
    (∀ w ∈ slots.flatten, SparesCode base w) →
    (∀ w ∈ slots.flatten, ∀ e ∈ trace base s, Spares w e) →
    ∃ t u, Serial base s t ∧ ABI s t ∧ Result base s t ∧
      Scheduled base (returnAddress s) slots (trace base s) s u ∧
      StateEq (applyStateWrites t slots.flatten) u

def PublicTraceClaim : Prop :=
  ∀ base s t, Entry base s → Entry base t → SamePublic s t → trace base s = trace base t

def DisclosureClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ABI s t ∧ Result base s t ∧
    ((descriptor s).count = rightLength s → (descriptor s).toJob.Valid → Cleared t)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .bin .. | .jcc .. | .jmp .. | .call .. | .ret => true
  | _ => false

def EffectsClaim : Prop :=
  ∀ base s, Entry base s → ∃ t, Serial base s t ∧ ambient t = ambient s ∧ t.ms = none

def requirements : Discv5.Baseline.Requirements where
  image := x86Bytes
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    ByteEquality.X86_64.instructions.all ByteEquality.X86_64.timingSafe = true ∧ TerminationClaim
  effects := EffectsClaim

end Libp2p.ByteComparison.X86_64
