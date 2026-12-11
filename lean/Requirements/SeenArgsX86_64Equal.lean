import Requirements.SeenArgsX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.SeenArgs.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient StateEq applyStateWrites)

def Run (base : Val) (s t : Cpu) : Prop := Retires base (callTrace base s) s t

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.mem = resultMemory s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.rip = ReturnWord s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    t.regs.rax = 0#64 ∧ t.ms = none ∧
    ∀ r : GPR, r ≠ .rax → r ≠ .rsp → t.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ (∀ a, ¬ OutputByte s a → t.mem.read a = s.mem.read a) ∧
    ∀ event ∈ callTrace base s, ∀ access ∈ event.2, ∀ i < access.2.2,
      let a := access.2.1 + BitVec.ofNat 64 i
      if access.1 then OutputByte s a
      else Span s.regs.rdi (stateBytes s) a ∨ Span s.regs.rsp 8 a

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ Runs base 10 s t ∧ t.rip = ReturnWord s ∧
    ∀ event ∈ callTrace base s, event.1 ≠ ReturnWord s

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧
      (∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) ∧
      (∀ event ∈ callTrace base s, ∀ write address n, (write, address, n) ∈ event.2 →
        ∀ i < n, address + BitVec.ofNat 64 i ≠ w.1)) →
    ∃ serial final, Run base s serial ∧ serial.mem = resultMemory s ∧
      Interleaves base (callTrace base s) s final ∧
        StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s u,
  Entry base s → Entry base u →
  s.regs.rdi = u.regs.rdi → (∀ i, output s i = output u i) → s.regs.rsp = u.regs.rsp →
  ∃ t v, Run base s t ∧ Run base u v ∧ callTrace base s = callTrace base u

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.mem = resultMemory s ∧ t.regs.rax = 0#64 ∧ t.flags.df = s.flags.df

def TimingClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ (callTrace base s).length = 10

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ t, Run base s t ∧ t.ms = none ∧ ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits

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

end Libp2p.SeenArgs.X86_64
