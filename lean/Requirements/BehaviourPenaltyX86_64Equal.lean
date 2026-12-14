import Requirements.BehaviourPenaltyX86_64
import Proofs.Baseline
import Models.VarintLengthX86_64Trace

namespace Libp2p.BehaviourPenalty.X86_64

open X86


def Protected (base : Val) (s : Cpu) (address : Val) : Prop :=
  (∃ i : Fin image.length, address = base + BitVec.ofNat 64 i.val) ∨ InWord address s.regs.rdi ∨
    InWord address s.regs.rsi ∨ InWord address s.regs.rsp

def Run (base : Val) (s final : Cpu) : Prop :=
  Retires base (callTrace base s) s final

def stickyBits (f : Exceptions) : BitVec 32 :=
  (if f.invalid then 1#32 else 0) |||
    (if f.overflow then 40#32 else if f.inexact then 32#32 else 0) |||
    (if f.denormalOperand then 2#32 else 0)

def stepCount (s : Cpu) : Nat := if (inputWord s).msb then 14 else 10

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.regs.rax = 0#64 ∧
    final.mem = referenceMemory s ∧
    final.mem.readSize .q s.regs.rdi = (result s).1 ∧
    final.mxcsr = (s.mxcsr ||| stickyBits (result s).2)

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    Preserved s final

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InWord a s.regs.rdi → final.mem.read a = s.mem.read a) ∧
    (∀ event ∈ callTrace base s, ∀ access ∈ event.2,
      ∀ i : Fin access.2.2, Protected base s (access.2.1 + BitVec.ofNat 64 i.val))

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ Runs base (stepCount s) s final ∧
    (callTrace base s).length = stepCount s ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base (stepCount s) s other → other = final) ∧
    ∀ event ∈ callTrace base s, event.1 ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base s w.1) →
    ∃ final, Interleaves base (callTrace base s) s final ∧
      final.regs.rax = 0#64 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
      ∀ i : Fin 8, final.mem.read (s.regs.rdi + BitVec.ofNat 64 i.val) =
        (referenceMemory s).read (s.regs.rdi + BitVec.ofNat 64 i.val)

def PublicTraceClaim : Prop := ∀ base s t,
  Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi →
  s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  (inputWord s).msb = (inputWord t).msb →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧
    callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.regs.rax = 0#64 ∧ Preserved s final

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .q _ _ | .bin .xor .d (.reg _ _) (.reg _ _) | .ret
  | .bin .test .q (.reg _ _) (.reg _ _) | .bin .and .d (.reg _ _) (.imm _)
  | .bin .or .q (.reg _ _) (.reg _ _) | .shift .shr .q (.reg _ _) (.imm8 _)
  | .jcc .s _ | .jmp _ | .vcvtsi2 .. | .varith .. | .vmovsld .. | .vmovsst .. => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧
    Runs base (stepCount s) s final

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.ms = none ∧ Preserved s final

def requirements : Discv5.Baseline.Requirements where
  image := sites.flatMap Prod.fst
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.BehaviourPenalty.X86_64
