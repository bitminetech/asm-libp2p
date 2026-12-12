import Models.PartialFlagsX86_64Contract
import Proofs.Baseline

namespace Libp2p.PartialFlags.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation Within)

def answer (s : Cpu) : Val := (input s).result

def events (b : Val) (s : Cpu) : List Observation :=
  trace b s.regs.rsp (input s)

def Run (rights : Rights) (b : Val) (s t : Cpu)  : Prop :=
  FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s (events b s) t

def readable (s : Cpu) (bytes : Nat) (a : Val) : Prop :=
  Region s.regs.rdi bytes a ∨ Region s.regs.rsi 16 a ∨ Region s.regs.rsp 8 a

def ReferenceClaim : Prop := ∀ rights b s bytes,
  Boundary rights b s bytes →
  ∃ final, Run rights b s final ∧ final.regs.rax = 0#64 ∧
    final.mem.readSize .q s.regs.rdx = answer s

def ABIClaim : Prop := ∀ rights b s bytes,
  Boundary rights b s bytes →
  ∃ final, Run rights b s final ∧ final.ms = none ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final

def MemoryClaim : Prop := ∀ rights b s bytes,
  Boundary rights b s bytes →
  ∃ final, Run rights b s final ∧
    (∀ a, ¬Region s.regs.rdx 8 a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ events b s, Within (readable s bytes) (Region s.regs.rdx 8) event

def TerminationClaim : Prop := ∀ rights b s bytes,
  Boundary rights b s bytes →
  ∃ final, Run rights b s final ∧
    (events b s).length ≤ 19 ∧
    (∀ trace other, FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s trace other →
      other = final ∧ trace = events b s) ∧
    ∀ event ∈ events b s, event.pc ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ rights b s bytes,
  Boundary rights b s bytes → ∀ slots : List (List Peer),
  slots.length = (events b s).length + 1 →
  (∀ w ∈ slots.flatten, rights.write w.1 1 ∧ SparesImage b w ∧
      ∀ event ∈ events b s, Spares w event) →
  ∃ final, Scheduled rights b (s.mem.readSize .q s.regs.rsp) slots (events b s) s final ∧
    final.regs.rax = 0#64 ∧ final.ms = none ∧
    final.mem.readSize .q s.regs.rdx = answer s

def PublicTraceClaim : Prop := ∀ rights b s t bytes,
  Boundary rights b s bytes → Boundary rights b t bytes →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  (input s).enabled = (input t).enabled →
  negotiated (input s).capability = negotiated (input t).capability →
  (input s).capabilityAddress = (input t).capabilityAddress →
  (input s).subscriptionAddress = (input t).subscriptionAddress →
  ∃ sf tf, Run rights b s sf ∧ Run rights b t tf ∧
    events b s = events b t

def DisclosureClaim : Prop := ∀ rights b s bytes,
  Boundary rights b s bytes →
  ∃ final, Run rights b s final ∧ final.regs.rax = 0#64 ∧
    final.mem = s.mem.writeSize .q s.regs.rdx (answer s)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .test .q _ _ | .bin .cmp .q _ _
  | .bin .add .q _ _ | .bin .xor .d _ _ | .bin .and .d _ _ | .ret
  | .imulr .q _ _ _ | .shift .shr .q _ (.imm8 3) | .jmp (.rel _) | .jcc .e _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ rights b s bytes, Boundary rights b s bytes →
  ∃ final, Run rights b s final ∧
    (events b s).length ≤ 19

def EffectsClaim : Prop := ∀ rights b s bytes,
  Boundary rights b s bytes →
  ∃ final, Run rights b s final ∧ final.ms = none ∧ Preserved s final ∧
    final.mem = s.mem.writeSize .q s.regs.rdx (answer s)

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

end Libp2p.PartialFlags.X86_64
