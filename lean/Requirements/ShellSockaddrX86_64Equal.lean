import Requirements.ShellSockaddrX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.ShellSockaddr.X86_64
open X86
open Libp2p.ShellRoom (InBytes)
open Libp2p.VarintLength.X86_64 (ambient)

def Run (layout : Layout) (base : Val) (s f : Cpu) : Prop :=
  Retires layout base (callTrace base s) s f

def DataRange (s : Cpu) (write : Bool) (a : Val) : Prop :=
  if write then Output s a else InBytes a s.regs.rdi 32 ∨ InBytes a s.regs.rsp 8

def count (s : Cpu) : Nat := if isIPv6 s then 19 else 17

def ReferenceClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.regs.rax = 0 ∧ f.mem = referenceMemory layout s ∧
    f.mem.readSize .q s.regs.rdx = resultLength (addressValue s)

def ABIClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
    f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rcx, .r8, .rsp] : List GPR) → f.regs.get r = s.regs.get r

def MemoryClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ (∀ a, ¬ Output s a → f.mem.read a = s.mem.read a) ∧
    ∀ event ∈ callTrace base s, ∀ access ∈ event.2, ∀ i : Fin access.2.2,
      DataRange s access.1 (access.2.1 + BitVec.ofNat 64 i.val)

def TerminationClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ Runs layout base (count s) s f ∧
    (callTrace base s).length = count s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ g, Runs layout base (count s) s g → g = f) ∧
    ∀ event ∈ callTrace base s, event.1 ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ (ReadOnly layout base s w.1 ∨ Output s w.1)) →
    ∃ f, Interleaves layout base (callTrace base s) s f ∧
      f.regs.rax = 0 ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      ∀ a, Output s a → f.mem.read a = (referenceMemory layout s).read a

def PublicTraceClaim (layout : Layout) : Prop := ∀ base s t,
  Entry layout base s → Entry layout base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx →
  s.regs.rsp = t.regs.rsp → s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  isIPv6 s = isIPv6 t → ∃ f g, Run layout base s f ∧ Run layout base t g ∧ callTrace base s = callTrace base t

def DisclosureClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.mem = referenceMemory layout s ∧
    f.regs.rax = 0 ∧ ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov _ _ _ | .ret | .rot .rol .w (.reg .r8 _) (.imm8 8)
  | .bin .xor .d (.reg .rax _) (.reg .rax _) | .bin .cmp .q (.reg .rcx _) (.imm 6)
  | .jcc .e 26 => true
  | _ => false

def TimingClaim (layout : Layout) : Prop := (instructions layout).all timingSafe = true ∧
  ∀ base s, Entry layout base s → ∃ f, Run layout base s f ∧ Runs layout base (count s) s f

def EffectsClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ f, Run layout base s f ∧ f.ms = none ∧ ambient f = ambient s

def requirements (layout : Layout) : Discv5.Baseline.Requirements where
  image := image layout
  reference := ReferenceClaim layout
  abi := ABIClaim layout
  memorySafety := MemoryClaim layout
  termination := TerminationClaim layout
  concurrency := ConcurrencyClaim layout
  publicTrace := PublicTraceClaim layout
  disclosure := DisclosureClaim layout
  timing := TimingClaim layout
  effects := EffectsClaim layout

def Linux.requirements : Discv5.Baseline.Requirements := X86_64.requirements .linux
def MacOS.requirements : Discv5.Baseline.Requirements := X86_64.requirements .macos
def Windows.requirements : Discv5.Baseline.Requirements := X86_64.requirements .windows

end Libp2p.ShellSockaddr.X86_64
