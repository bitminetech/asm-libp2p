import Requirements.DecayX86_64
import Proofs.Baseline

namespace Libp2p.Decay.X86_64

open X86

def referenceMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.rdi (output s)
def accruedFlags (s : Cpu) : BitVec 32 := (s.mxcsr ||| multiplicationFlags s) ||| comparisonFlags s
def Run (base : Val) (s final : Cpu) : Prop := Retires base (callTrace base s) s final

def InWord (a base : Val) : Prop := ∃ i : Fin 8, a = base + BitVec.ofNat 64 i.val

def Authorized (s : Cpu) (a : Val) : Prop :=
  InWord a s.regs.rdi ∨ InWord a s.regs.rsi ∨ InWord a s.regs.rdx ∨ InWord a s.regs.rsp

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  (∃ i : Fin image.length, a = base + BitVec.ofNat 64 i.val) ∨ Authorized s a

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.regs.rax = 0 ∧ final.mem = referenceMemory s ∧
    final.mem.readSize .q s.regs.rdi = output s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ GprsKept s final ∧ XmmKept s final

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ (∀ a, ¬ InWord a s.regs.rdi → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ callTrace base s, ∀ write p n, event.2 = some (write, p, n) →
      ∀ i : Fin n, Authorized s (p + BitVec.ofNat 64 i.val)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Run base s other → other = final) ∧
    (∀ event ∈ callTrace base s, event.1 ≠ s.mem.readSize .q s.regs.rsp) ∧ (callTrace base s).length ≤ 14

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, X86.canonical w.1 = true ∧ ¬ Protected base s w.1) →
    ∃ final, Interleaves base (callTrace base s) s final ∧ final.regs.rax = 0 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.ms = none ∧ final.mxcsr = accruedFlags s ∧
      ∀ i : Fin 8, final.mem.read (s.regs.rdi + BitVec.ofNat 64 i.val) =
        (referenceMemory s).read (s.regs.rdi + BitVec.ofNat 64 i.val)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx →
  s.regs.rsp = t.regs.rsp → s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  counter s = counter t → factor s = factor t → threshold s = threshold t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.regs.rax = 0 ∧ final.mxcsr = accruedFlags s

def TimingClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (callTrace base s).length = if below (product s) (threshold s) then 14 else 13

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.ms = none ∧ final.mxcsr = accruedFlags s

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

end Libp2p.Decay.X86_64
