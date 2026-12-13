import Requirements.NoiseOutX86_64
import Proofs.Baseline

namespace Libp2p.NoiseOut.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient)

def Run (base : Val) (s t : Cpu) : Prop := Retires base (callTrace base s) s t

def writeFootprint (s : Cpu) (a : Val) : Prop :=
  InBytes a (s.regs.rdi + 152) 8 ∨ InBytes a (s.regs.rdi + 1624) 8 ∨ InBytes a s.regs.rdx 8

def stepsFor (s : Cpu) : Nat := if fits s then if transport s then 14 else 15 else 8

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.regs.rax = expectedStatus s ∧ final.mem = expectedMemory s ∧
    (fits s = false → final.mem = s.mem) ∧
    (fits s = true → final.mem.readSize .q s.regs.rdx = used s)

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
    (∀ r : GPR, r ∉ [GPR.rax, .rcx, .r8, .rsp] → final.regs.get r = s.regs.get r) ∧
    ambient final = ambient s

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ writeFootprint s a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ callTrace base s, ∀ access ∈ event.2,
      ∀ i : Fin access.2.2, Protected base s (access.2.1 + BitVec.ofNat 64 i.val)

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ Runs base (stepsFor s) s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base (stepsFor s) s other → other = final) ∧
    ∀ event ∈ callTrace base s, event.1 ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base s w.1) →
    ∃ final, Interleaves base (callTrace base s) s final ∧ final.regs.rax = expectedStatus s ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
      ∀ a, Protected base s a → final.mem.read a = (expectedMemory s).read a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  used s = used t → wanted s = wanted t → transport s = transport t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = expectedMemory s ∧ final.regs.rax = expectedStatus s ∧
    ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .mov .d (.reg _ _) (.imm _) | .bin .xor .d (.reg _ _) (.reg _ _)
  | .bin .cmp .q (.reg _ _) (.reg _ _) | .bin .add .q (.reg _ _) (.reg _ _)
  | .bin .sub .q (.reg _ _) (.reg _ _) | .bin .test .q (.mem _) (.imm _)
  | .jcc .a _ | .jcc .ne _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧ (callTrace base s).length = stepsFor s

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.ms = none ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits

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

end Libp2p.NoiseOut.X86_64
