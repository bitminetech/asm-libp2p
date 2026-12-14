import Requirements.ShellLayoutX86_64
import Proofs.Baseline

namespace Libp2p.ShellLayout.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites Preserved)

def Run (base : Val) (s final : Cpu) : Prop :=
  Retires base (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.regs.rax = (reference (params s)).status ∧ final.mem = referenceMemory s ∧
    match reference (params s) with
    | .invalidConfig => final.mem = s.mem
    | .ok n => n < 2 ^ 64 ∧ n % 8 = 0 ∧ final.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 n

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧
    final.ms = none ∧ Preserved final.regs s.regs

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (∀ a, (∀ i < 48, a ≠ s.regs.rsi + BitVec.ofNat 64 i) → final.mem.read a = s.mem.read a) ∧
  ∀ event ∈ callTrace base s, ∀ write p n, (write, p, n) ∈ event.2 →
    n = 8 ∧
    (if write then Field s.regs.rsi p
      else p = s.regs.rdi ∨ p = s.regs.rdi + 8#64 ∨ p = s.regs.rsp)

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  Runs base (callTrace base s).length s final ∧
  (callTrace base s).length ≤ 28 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
  (∀ other, Runs base (callTrace base s).length s other → other = final) ∧
  (∀ event ∈ callTrace base s, event.1 ≠ s.mem.readSize .q s.regs.rsp)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ (slots : List (List (Val × BitVec 8))), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ i < 16, s.regs.rdi + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ i < 48, s.regs.rsi + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ w.1) →
    ∃ final, Interleaves base (callTrace base s) s final ∧
      final.regs.rax = (reference (params s)).status ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
      ∀ i < 48, final.mem.read (s.regs.rsi + BitVec.ofNat 64 i) =
        (referenceMemory s).read (s.regs.rsi + BitVec.ofNat 64 i)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp → params s = params t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = referenceMemory s ∧ final.regs.rax = (reference (params s)).status ∧
  ambient final = ambient s

/-- Scalar x86-64 timing profile assumes data-independent ALU latency,
including integer multiplication. The selected branches and addresses are public. -/
def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov _ _ _ | .bin _ _ _ _ | .jcc _ _ | .lea _ _ _ | .imulr _ _ _ _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧
    Runs base (callTrace base s).length s final ∧ (callTrace base s).length ≤ 28

def EffectsClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧ ambient final = ambient s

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

end Libp2p.ShellLayout.X86_64
