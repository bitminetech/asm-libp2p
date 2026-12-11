import Requirements.ParamsX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.Params.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient)

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  (∃ i : Fin image.length, a = base + BitVec.ofNat 64 i.val) ∨
    InWord a s.regs.rsi ∨ InWord a s.regs.rdx ∨ InWord a s.regs.rsp ∨ InState s a

def Run (base : Val) (s final : Cpu) : Prop :=
  Retires base (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.regs.rax = 0#64 ∧
    final.mem = referenceMemory s ∧
    final.mem.readSize .q s.regs.rdx = result (tableStart s) (indexValue s) (used s) (flags s) (scoring s) ∧
    (active (used s) (flags s) (scoring s) →
      0 < (final.mem.readSize .q s.regs.rdx).toNat ∧
      (final.mem.readSize .q s.regs.rdx).toNat + paramsSize ≤ stateSize s ∧
      (final.mem.readSize .q s.regs.rdx).toNat % 8 = 0)

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rcx, .rsi, .rsp] : List GPR) → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InWord a s.regs.rdx → final.mem.read a = s.mem.read a) ∧
    (∀ event ∈ callTrace base s, ∀ access ∈ event.2,
      ∀ i : Fin access.2.2, Protected base s (access.2.1 + BitVec.ofNat 64 i.val))

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ Runs base (path).length s final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base (path).length s other → other = final) ∧
    ∀ event ∈ callTrace base s, event.1 ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base s w.1) →
    ∃ final, Interleaves base (callTrace base s) s final ∧
      final.regs.rax = 0#64 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
      ∀ i : Fin 8, final.mem.read (s.regs.rdx + BitVec.ofNat 64 i.val) =
        (referenceMemory s).read (s.regs.rdx + BitVec.ofNat 64 i.val)

def PublicTraceClaim : Prop := ∀ base s t,
  Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi →
  indexValue s = indexValue t → tableStart s = tableStart t →
  s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  s.regs.rdx = t.regs.rdx →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧
    callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.regs.rax = 0#64 ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .q _ _ | .lea .q _ _ | .imulr .q _ (.mem _) (some 456) | .bin .xor .d (.reg _ _) (.reg _ _)
  | .bin .add .q (.reg _ _) (.mem _) | .bin .add .q (.reg _ _) (.imm 320)
  | .bin .cmp .q (.mem _) (.imm 0) | .bin .test .q (.mem _) (.imm 2)
  | .cmov .e .q .rax (.reg .rcx) | .ret => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧
    Runs base (path).length s final ∧
    (callTrace base s).length = 14

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.ms = none ∧ ambient final = ambient s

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

end Libp2p.Params.X86_64
