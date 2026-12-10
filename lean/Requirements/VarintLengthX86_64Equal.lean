import Proofs.Baseline
import Models.VarintLengthX86_64Trace

namespace Libp2p.VarintLength.X86_64
open X86

/-- Caller-owned aligned extents and executable image for the internal leaf. -/
structure Entry (base : Val) (s : Cpu) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.ms = none
  pc : s.rip = base
  loopTarget : canonical (s.rip + 8#64) = true
  exitTarget : canonical (s.rip + 26#64) = true
  returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : (s.mem.readSize .q s.regs.rsp - base).toNat ∉ offsets
  returnSeparate : ReturnDisjoint s
  codeSeparate : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  inputExtent : s.regs.rdi.toNat + 8 ≤ 2^64
  outputExtent : s.regs.rsi.toNat + 8 ≤ 2^64
  stackExtent : s.regs.rsp.toNat + 8 ≤ 2^64
  codeExtent : base.toNat + image.length ≤ 2^64
  separate : ∀ i < 8, ∀ j < 8, s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j

def Run (base : Val) (s final : Cpu) : Prop := Retires base s (callTrace base s) final
def value (s : Cpu) : Nat := reference (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))

def ReferenceClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (value s)) ∧
  final.mem.readSize .q s.regs.rsi = BitVec.ofNat 64 (value s) ∧ final.regs.rax = 0

def ABIClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧ Preserved final.regs s.regs ∧
  final.regs.rsp = s.regs.rsp + 8 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none

def MemoryClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (value s)) ∧
  ∀ event ∈ callTrace base s,
    (event.read = none ∨ event.read = some (s.regs.rdi, 8) ∨ event.read = some (s.regs.rsp, 8)) ∧
    (event.write = none ∨ event.write = some (s.regs.rsi, 8))

def TerminationClaim : Prop := ∀ base s, Entry base s → ∃ final trace, Run base s final ∧ trace.length ≤ 52 ∧
  Replay base (s.mem.readSize .q s.regs.rsp) s trace final

def ConcurrencyClaim : Prop := ∀ base s t events, Retires base s events t → ImageLoaded base s.mem →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = events.length + 1 →
  (∀ w ∈ slots.flatten, ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) →
  (∀ e ∈ events, ∀ p n, e.write = some (p,n) →
    ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) →
  (∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ p n, e.read = some (p,n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1) →
  (∀ w ∈ slots.flatten, ∀ e ∈ events, ∀ p n, e.write = some (p,n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i) →
  ∃ final, Interleaves base s events final ∧ StateEq (applyStateWrites t slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rdi = t.mem.readSize .q t.regs.rdi →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧
  final.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (value s)) ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q (.reg .rdx) (.mem _) => true
  | .mov .d (.reg .rax) (.imm _) => true
  | .bin .cmp .q (.reg .rdx) (.imm _) => true
  | .jcc .b _ => true
  | .shift .shr .q (.reg .rdx) (.imm8 _) => true
  | .un .inc .q (.reg .rax) => true
  | .jmp (.rel _) => true
  | .mov .q (.mem _) (.reg .rax) => true
  | .bin .xor .d (.reg .rax) (.reg .rax) => true
  | .ret => true
  | _ => false

def TimingClaim : Prop := image.length = 32 ∧ instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final trace, Run base s final ∧ trace.length ≤ 52 ∧
    Replay base (s.mem.readSize .q s.regs.rsp) s trace final

def AmbientClaim : Prop := ∀ base s, Entry base s → ∃ final, Run base s final ∧ ambient final = ambient s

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
  effects := AmbientClaim

end Libp2p.VarintLength.X86_64
