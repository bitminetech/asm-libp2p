import Requirements.EventRoomX86_64
import Proofs.Baseline
import Models.VarintLengthX86_64Trace

namespace Libp2p.EventRoom.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient)

def Protected (base : Val) (s : Cpu) (address : Val) : Prop :=
  (∃ i : Fin image.length, address = base + BitVec.ofNat 64 i.val) ∨ InBytes address s.regs.rdi (stateSize s).toNat ∨
    InBytes address s.regs.rsi (size s).toNat ∨ InWord address s.regs.rdx ∨ InWord address s.regs.rsp

def Run (base : Val) (s final : Cpu) : Prop :=
  Retires base (callTrace base s) s final

def stepsFor (tag : Val) : Nat :=
  if tag = 24 then 16 else if tag = 4 then 12
  else if tag = 21 then 14 else if tag = 6 then 13
  else if tag = 3 then 15 else if tag = 8 then 17 else 18

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.regs.rax = 0#64 ∧
    final.mem = referenceMemory s ∧
    final.mem.readSize .q s.regs.rdx = result s

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rsp, .rcx, .r8, .r9, .r10] : List GPR) → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InWord a s.regs.rdx → final.mem.read a = s.mem.read a) ∧
    (∀ event ∈ callTrace base s, ∀ access ∈ event.2,
      ∀ i : Fin access.2.2, Protected base s (access.2.1 + BitVec.ofNat 64 i.val))

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ Runs base (stepsFor (kind s)) s final ∧
    (callTrace base s).length = stepsFor (kind s) ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base (stepsFor (kind s)) s other → other = final) ∧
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
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx →
  s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp → kind s = kind t →
  (kind s = 24 → quicAddress s = quicAddress t) →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧
    callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.regs.rax = 0#64 ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .q _ _ | .mov .d (.reg _ _) (.imm _) | .bin .xor .d (.reg _ _) (.reg _ _)
  | .bin .cmp .q (.reg _ _) (.imm _) | .bin .add .q (.reg _ _) (.imm _)
  | .bin .cmp .q (.reg _ _) (.mem _) | .bin .add .q (.reg _ _) (.reg _ _)
  | .bin .sub .q (.reg _ _) (.imm _) | .bin .sub .q (.reg _ _) (.mem _)
  | .cmov .b .q _ (.reg _ _)
  | .shift .shl .q (.reg _ _) (.imm8 4) | .jcc .e _ | .jcc .ne _ | .jmp (.rel _) | .ret => true
  | _ => false

def TimingClaim : Prop := (instructions).all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧
    Runs base (stepsFor (kind s)) s final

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

end Libp2p.EventRoom.X86_64
