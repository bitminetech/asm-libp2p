import Requirements.GsProposalX86_64
import Proofs.Baseline

namespace Libp2p.GsProposal.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites ReadEq)

def Run (base : Val) (s final : Cpu) : Prop := Retires base (callTrace base s) s final

def ReferenceClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.regs.rax = 0#64 ∧ final.mem = referenceMemory s ∧
    final.mem.readSize .q (output s) = (result s).1 ∧
    final.mem.readSize .q (output s + 8) = (result s).2

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8#64 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rcx, .r8, .r9, .rsp] : List GPR) → final.regs.get r = s.regs.get r

def AllowedAccess (base : Val) (s : Cpu) (address : Val) (writing : Bool) : Prop :=
  if writing then InBytes address (output s) outputBytes else
    InBytes address (config s) configExtent ∨ InBytes address (input s) 8 ∨
    InBytes address base codeAndTable ∨ InBytes address s.regs.rsp 8

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧
    (∀ a, ¬ InBytes a (output s) outputBytes → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ callTrace base s, ∀ access ∈ event.2, ∀ i : Fin access.2.2,
      AllowedAccess base s (access.2.1 + BitVec.ofNat 64 i.val) access.1

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ Runs base 13 s final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base 13 s other → other = final) ∧
    ∀ event ∈ callTrace base s, event.1 ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List (Val × BitVec 8)), slots.length = (callTrace base s).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial final, Run base s serial ∧ serial.mem = referenceMemory s ∧
      Interleaves base (callTrace base s) s final ∧
      final = { applyStateWrites serial slots.flatten with mem := final.mem } ∧
      ReadEq final.mem (applyStateWrites serial slots.flatten).mem ∧
      ∀ i : Fin outputBytes,
        let a := output s + BitVec.ofNat 64 i.val
        final.mem.read a = (referenceMemory s).read a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  config s = config t → input s = input t → output s = output t → s.regs.rsp = t.regs.rsp →
  v12 s = v12 t → v13 s = v13 t → index s = index t →
  ∃ sf tf, Run base s sf ∧ Run base t tf ∧ callTrace base s = callTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
    final.regs.rax = 0#64 ∧ ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits

def timingSafe (inst : Instr) : Bool :=
  match inst.op with
  | .mov .q _ _ | .cmov .b .q _ (.reg _ _) | .bin .xor .d (.reg _ _) (.reg _ _)
  | .bin .add .q (.reg _ _) (.mem _) | .bin .sub .q (.reg _ _) (.mem _)
  | .shift .shl .q (.reg _ _) (.imm8 4) | .lea .q _ _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s, Entry base s → ∃ final, Run base s final ∧ Runs base 13 s final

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

end Libp2p.GsProposal.X86_64
