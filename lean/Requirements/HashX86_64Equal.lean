import Requirements.HashX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.Hash.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq)

def ReadAllowed (s : Cpu) (b : List UInt8) (a : Addr) : Prop :=
  Span s.regs.rdi b.length a ∨ Span s.regs.rsi 8 a ∨ Span s.regs.rsp 8 a

def WriteAllowed (s : Cpu) (a : Addr) : Prop := Span s.regs.rdx 8 a

def Protected (base : Addr) (s : Cpu) (b : List UInt8) (a : Addr) : Prop :=
  Span base image.length a ∨ ReadAllowed s b a ∨ WriteAllowed s a

def Run (base : Addr) (s : Cpu) (b : List UInt8) (final : Cpu) : Prop :=
  Retires base (callTrace base s b) s final

def ReferenceClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.regs.rax = 0 ∧ final.mem = referenceMemory s b

def ABIClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
    ∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    (∀ event ∈ callTrace base s b, ∀ direction p n, (direction, p, n) ∈ event.2 →
      ∀ i : Fin n, if direction then WriteAllowed s (atByte p i.val) else ReadAllowed s b (atByte p i.val)) ∧
    (∀ a, ¬ WriteAllowed s a → final.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ Runs base (callTrace base s b).length s final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base (callTrace base s b).length s other → other = final) ∧
    (∀ event ∈ callTrace base s b, event.1 ≠ s.mem.readSize .q s.regs.rsp)

def ConcurrencyClaim : Prop := ∀ base s b, Entry base s b →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s b).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base s b w.1) →
    ∃ serial, Run base s b serial ∧ serial.mem = referenceMemory s b ∧ serial.regs.rax = 0 ∧
      ∃ final, Interleaves base (callTrace base s b) s final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t b c, Entry base s b → Entry base t c →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx →
  s.regs.rsp = t.regs.rsp → b.length = c.length →
  ∃ sf tf, Run base s b sf ∧ Run base t c tf ∧ callTrace base s b = callTrace base t c

def DisclosureClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    final.regs.rax = 0 ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov _ _ _ | .bin .test .q _ _ | .jcc .e _ | .movx .zero .d .b _ _
  | .bin .xor .q _ _ | .imulr .q _ _ none | .un .inc .q _ | .un .dec .q _
  | .jmp (.rel _) | .bin .xor .d _ _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s b, Entry base s b →
    ∃ final, Run base s b final ∧ Runs base (callTrace base s b).length s final ∧
      (callTrace base s b).length ≤ 8 + 8 * b.length

def EffectsClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.ms = none ∧ ambient final = ambient s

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

end Libp2p.Hash.X86_64
