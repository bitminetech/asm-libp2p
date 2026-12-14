import Requirements.FanoutClearTopicX86_64
import Models.VarintLengthX86_64Trace

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (StateEq ambient)

def Run (base : Val) (s t : Cpu) : Prop := Retires base (fullTrace base s) s t

def expectedMemory (s : Cpu) : Mem :=
  ((input s).updates (input s).peers).foldl (fun m (p,v) => m.writeSize .q p v) s.mem

def DataAt (s : Cpu) (n : Nat) (a : Val) (write : Bool) : Prop :=
  Span (frame s) 72 a ∨
  (write = false ∧ (Span (input s).state (input s).bytes a ∨ Span (input s).query 16 a)) ∨
  (n < (input s).peers ∧
    (Span ((input s).flagsAddress n) 8 a ∨ Span (input s).countAddress 8 a))

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.regs.rax = status ∧ t.mem.readSize .q (input s).countAddress = 0 ∧
    ∀ a, ¬ Span (frame s) 72 a → t.mem.read a = (expectedMemory s).read a

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.rip = returnPC s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    (∀ r : GPR, r ∉ [.rax,.rcx,.rdx,.rsi,.rdi,.rsp] → t.regs.get r = s.regs.get r)

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧
    (∀ o ∈ fullTrace base s, ∀ w a n, (w,a,n) ∈ o.2 →
      ∀ j : Fin n, ∃ peer, DataAt s peer (a + BitVec.ofNat 64 j.val) w) ∧
    (∀ a, ¬ Span (frame s) 72 a →
      (∀ w ∈ (input s).updates (input s).peers, ¬ Span w.1 8 a) → t.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.rip = returnPC s ∧
    (∀ e ∈ fullTrace base s, e.1 ≠ returnPC s) ∧ (∀ u, Run base s u → u = t)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List PeerWrite), slots.length = (fullTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, ¬ Protected base s w.1) →
    ∃ t u, Run base s t ∧ Interleaves base (fullTrace base s) slots s u ∧
      StateEq (applyWrites t slots.flatten) u ∧
      (∀ a, Protected base s a → u.mem.read a = t.mem.read a)

def PublicAgreement (s t : Cpu) : Prop :=
  (input s).state = (input t).state ∧ (input s).query = (input t).query ∧ s.regs.rsp = t.regs.rsp ∧
  (input s).peers = (input t).peers ∧ (input s).countAddress = (input t).countAddress ∧
  (∀ n < (input s).peers, (input s).flagsAddress n = (input t).flagsAddress n ∧
    member ((input s).flags n) = member ((input t).flags n))

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t → PublicAgreement s t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ fullTrace base s = fullTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ (∀ a, ¬ Span (frame s) 72 a → t.mem.read a = (expectedMemory s).read a) ∧
    t.regs.rax = status ∧ ambient t = ambient s

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .push .q (.reg _) | .pop .q (.reg _) | .mov .q _ _ | .lea .q _ _
  | .bin .sub .q (.reg _) (.imm _) | .bin .add .q (.reg _) (.imm _)
  | .bin .add .q (.reg _) (.reg _) | .bin .xor .d (.reg _) (.reg _)
  | .bin .cmp .q (.reg _) (.mem _) | .bin .test .q (.reg _) (.imm _)
  | .bin .and .q (.reg _) (.imm _) | .jcc _ _ | .call (.rel _) | .jmp (.rel _)
  | .un .inc .q (.reg _) | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  PeerTopicAt.X86_64.instructions.all PeerTopicAt.X86_64.timingSafe = true ∧
  ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ (fullTrace base s).length ≤ 19 + 28*(input s).peers

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ ambient t = ambient s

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

end Libp2p.FanoutClearTopic.X86_64
