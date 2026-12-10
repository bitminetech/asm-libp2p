import Models.NoiseNonceX86_64
import Proofs.Baseline

namespace Libp2p.NoiseNonce.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient Preserved Observation StateEq applyStateWrites)

structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ∀ i ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ base + BitVec.ofNat 64 i
  returnSeparate : ∀ i < 8, ∀ j < 16, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  codeSeparate : ∀ i < image.length, ∀ j < 16, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  inputExtent : s.regs.rdi.toNat + 8 ≤ 2^64
  outputExtent : s.regs.rsi.toNat + 16 ≤ 2^64
  stackExtent : s.regs.rsp.toNat + 8 ≤ 2^64
  codeExtent : base.toNat + image.length ≤ 2^64
  separate : ∀ i < 8, ∀ j < 16, s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j

def Run (base : Val) (s final : Cpu) : Prop := Retires base s (trace base s) final

def outcome (s final : Cpu) : Vector UInt8 16 × UInt64 :=
  (wordBytes (final.mem.readSize .q s.regs.rsi) ++ wordBytes (final.mem.readSize .q (s.regs.rsi + 8)),
    UInt64.ofBitVec final.regs.rax)

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  outcome s final = reference (UInt64.ofBitVec (counter s))

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  Preserved final.regs s.regs ∧ final.regs.rsp = s.regs.rsp + 8 ∧
  final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (∀ event ∈ trace base s,
      (event.read = none ∨ event.read = some (s.regs.rdi, 8) ∨ event.read = some (s.regs.rsp, 8)) ∧
      (event.write = none ∨ event.write = some (s.regs.rsi, 8) ∨ event.write = some (s.regs.rsi + 8, 8))) ∧
  (∀ a, (∀ i < 16, a ≠ s.regs.rsi + BitVec.ofNat 64 i) → final.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  (trace base s).length = 8 ∧ Replay base (s.mem.readSize .q s.regs.rsp) s (trace base s) final

def ConcurrencyClaim : Prop := ∀ base s, Entry base s → ∃ t, Run base s t ∧
  ∀ slots : List (List (Val × BitVec 8)), slots.length = 9 →
    (∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ e ∈ trace base s, ∀ p n, e.read = some (p,n) →
      ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ e ∈ trace base s, ∀ p n, e.write = some (p,n) →
      ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i) →
    ∃ final, Interleaves base s (trace base s) final ∧ StateEq (applyStateWrites t slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ trace base s = trace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = writeOutput s ∧ outcome s final = reference (UInt64.ofBitVec (counter s))

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .shift .shl .q _ (.imm8 _) | .shift .shr .q _ (.imm8 _)
  | .bin .xor .d (.reg .rax) (.reg .rax) | .ret => true
  | _ => false

def TimingClaim : Prop := image.length = 24 ∧ instructions.all timingSafe = true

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

end Libp2p.NoiseNonce.X86_64
