import Requirements.SeenTailX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.SeenTail.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient)

def Protected (base : Val) (s : Cpu) (a : Val) : Prop :=
  (∃ i : Fin image.length, a = base + BitVec.ofNat 64 i.val) ∨
    InWord a s.regs.rsi ∨ InWord a s.regs.rsp ∨ InState s a

def Run (base : Val) (s final : Cpu) : Prop :=
  Retires base (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.regs.rax = 0#64 ∧ final.mem = referenceMemory s ∧
    let value := (final.mem.readSize .q s.regs.rsi).toNat
    value = offset (entriesWord s).toNat (countWord s).toNat (headWord s).toNat (usedWord s).toNat ∧
      if (usedWord s).toNat = 0 then value = 0
      else 0 < value ∧ value % 8 = 0 ∧ value + entryBytes ≤ stateSize s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rcx, .rdx, .r8, .rsp] : List GPR) → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InWord a s.regs.rsi → final.mem.read a = s.mem.read a) ∧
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
      ∀ i : Fin 8, final.mem.read (s.regs.rsi + BitVec.ofNat 64 i.val) =
        (referenceMemory s).read (s.regs.rsi + BitVec.ofNat 64 i.val)

def PublicTraceClaim : Prop := ∀ base s t,
  Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi →
  s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧
    callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.regs.rax = 0#64 ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .q _ _ | .imulr .q _ (.reg _ _) (some 96) | .bin .xor .d (.reg _ _) (.reg _ _)
  | .bin .add .q (.reg _ _) _ | .bin .sub .q (.reg _ _) (.reg _ _)
  | .bin .and .q (.reg _ _) (.reg _ _) | .un .neg .q (.reg _ _)
  | .shift .sar .q (.reg _ _) (.imm8 63) | .ret => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧
    Runs base (path).length s final ∧
    (callTrace base s).length = 16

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

end Libp2p.SeenTail.X86_64
