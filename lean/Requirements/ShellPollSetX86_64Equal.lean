import Requirements.ShellPollSetX86_64
import Proofs.Baseline

namespace Libp2p.ShellPollSet.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient)

def Run (layout : Layout) (base : Val) (s final : Cpu) : Prop :=
  Retires layout base (callTrace layout base s) s final

def ReferenceClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.regs.rax = 0#64 ∧
    final.mem = referenceMemory layout s

def ABIClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rsi, .rdi, .rdx, .rcx, .rsp] : List GPR) → final.regs.get r = s.regs.get r

def MemoryClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧
    (∀ a, ¬ InBytes a (record layout s) layout.stride → final.mem.read a = s.mem.read a) ∧
    (∀ i : Fin 4, layout = .windows →
      final.mem.read (record layout s + BitVec.ofNat 64 (12 + i.val)) =
        s.mem.read (record layout s + BitVec.ofNat 64 (12 + i.val))) ∧
    (∃ count, (indexWord s).toNat < count ∧
      (record layout s).toNat = s.regs.rcx.toNat + (indexWord s).toNat * layout.stride ∧
      (record layout s).toNat + layout.stride ≤ s.regs.rcx.toNat + count * layout.stride ∧
      s.regs.rcx.toNat + count * layout.stride ≤ 2 ^ 64 ∧ (record layout s).toNat % 8 = 0) ∧
    (∀ event ∈ callTrace layout base s, ∀ access ∈ event.2,
      ∀ i : Fin access.2.2, Protected layout base s (access.2.1 + BitVec.ofNat 64 i.val))

def TerminationClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ Runs layout base (path layout).length s final ∧
    (callTrace layout base s).length = (if layout = .posix then 9 else 10) ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs layout base (path layout).length s other → other = final) ∧
    ∀ event ∈ callTrace layout base s, event.1 ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace layout base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected layout base s w.1) →
    ∃ final, Interleaves layout base (callTrace layout base s) s final ∧
      final.regs.rax = 0#64 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
      ∀ i : Fin layout.stride, final.mem.read (record layout s + BitVec.ofNat 64 i.val) =
        (referenceMemory layout s).read (record layout s + BitVec.ofNat 64 i.val)

def PublicTraceClaim (layout : Layout) : Prop := ∀ base s t,
  Entry layout base s → Entry layout base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi →
  s.regs.rdx = t.regs.rdx → s.regs.rcx = t.regs.rcx → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  indexWord s = indexWord t →
  ∃ sf tf, Run layout base s sf ∧ Run layout base t tf ∧
    callTrace layout base s = callTrace layout base t

def DisclosureClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.mem = referenceMemory layout s ∧
    final.regs.rax = 0#64 ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov _ _ _ | .movx .zero .d .w .rsi _ | .lea .q .rcx _ | .bin .xor .d (.reg .rax) (.reg .rax)
  | .shift .shl .q (.reg .rdx) (.imm8 4) | .ret => true
  | _ => false

def TimingClaim (layout : Layout) : Prop := (instructions layout).all timingSafe = true ∧
  ∀ base s, Entry layout base s → ∃ final, Run layout base s final ∧
    Runs layout base (path layout).length s final

def EffectsClaim (layout : Layout) : Prop := ∀ base s, Entry layout base s →
  ∃ final, Run layout base s final ∧ final.ms = none ∧ ambient final = ambient s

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

def POSIX.requirements := Libp2p.ShellPollSet.X86_64.requirements .posix
def Windows.requirements := Libp2p.ShellPollSet.X86_64.requirements .windows

end Libp2p.ShellPollSet.X86_64
