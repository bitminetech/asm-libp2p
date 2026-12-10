import Proofs.Baseline
import Proofs.VarintPutX86_64Concurrency

namespace Libp2p.VarintPut.X86_64
open X86

/-- The internal x86-64 leaf uses RSI and RDI on all three platforms. -/
structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  loopTarget : canonical (base + 23#64) = true
  exitTarget : canonical (base + 50#64) = true
  returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : (s.mem.readSize .q s.regs.rsp - base).toNat ∉ offsets
  codeSeparate : ∀ i < image.length, ∀ j < 24,
    base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  stackSeparate : ∀ i < 8, ∀ j < 24,
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  inputExtent : s.regs.rdi.toNat + 8 ≤ 2^64
  outputExtent : s.regs.rsi.toNat + 24 ≤ 2^64
  stackExtent : s.regs.rsp.toNat + 8 ≤ 2^64
  codeExtent : base.toNat + image.length ≤ 2^64
  bufferSeparate : ∀ a, Region s.regs.rdi 8 a → ¬ Region s.regs.rsi 24 a

def Run (base : Val) (s final : Cpu) : Prop :=
  Replay base (s.mem.readSize .q s.regs.rsp) s (callTrace base s) final

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.regs.rax = 0 ∧ Output s final.mem

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  preservedRegs final.regs = preservedRegs s.regs ∧ final.regs.rsp = s.regs.rsp + 8 ∧
  final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (∀ event ∈ callTrace base s, Within (CallRead s) (Region s.regs.rsi 24) event) ∧
  (∀ a, ¬ Region s.regs.rsi 24 a → final.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (callTrace base s).length ≤ 85 ∧ final.rip = s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length →
  (∀ w ∈ slots.flatten, ¬ Region base image.length w.1 ∧ ¬ CallRead s w.1 ∧ ¬ Region s.regs.rsi 24 w.1) →
  ∃ final, Interleaves base (s.mem.readSize .q s.regs.rsp) s (callTrace base s) final ∧
    final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
    preservedRegs final.regs = preservedRegs s.regs ∧ Output s final.mem ∧
    (∀ a, ¬ Region s.regs.rsi 24 a → final.mem.read a = (applyStateWrites s slots.flatten).mem.read a)

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rdi = t.mem.readSize .q t.regs.rdi →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  Output s final.mem ∧ ambient final = ambient s ∧
    ∀ a, ¬ Region s.regs.rsi 24 a → final.mem.read a = s.mem.read a

/-- The ISA model's scalar integer, direct branch and return forms for this leaf. -/
def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q (.reg .rdx) (.mem _) | .mov .q (.mem _) (.imm _)
  | .mov .q (.mem _) (.reg .rcx) | .mov .b (.mem _) (.reg _)
  | .mov .d (.reg .rax) (.reg .rdx) | .lea .q .rcx _
  | .bin .cmp .q (.reg .rdx) (.imm _) | .bin .or .d (.reg .rax) (.imm _)
  | .bin .sub .q (.reg .rcx) (.reg .rsi) | .bin .sub .q (.reg .rcx) (.imm _)
  | .bin .xor .d (.reg .rax) (.reg .rax) | .un .inc .q (.reg .rcx)
  | .shift .shr .q (.reg .rdx) (.imm8 _) | .jcc .b _ | .jmp (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := image.length = 68 ∧ instructions.all timingSafe = true ∧
  (offsets.zip instructions).map (fun site => site.1 + site.2.len) =
    offsets.drop 1 ++ [image.length] ∧ TerminationClaim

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

end Libp2p.VarintPut.X86_64
