import Requirements.MuxRstX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.MuxRst.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq)

def InState (s : Cpu) (a : Addr) : Prop :=
  ∃ i < queueBytes, a = stateAddr s i

def InInput (s : Cpu) (a : Addr) : Prop :=
  ∃ i < inputBytes, a = inputAddr s i

def InStack (s : Cpu) (a : Addr) : Prop :=
  ∃ i : Fin 8, a = s.regs.rsp + BitVec.ofNat 64 i.val

def Protected (base : Addr) (s : Cpu) (a : Addr) : Prop :=
  (∃ i : Fin image.length, a = base + BitVec.ofNat 64 i.val) ∨
  InState s a ∨ InInput s a ∨ InStack s a

def WriteAllowed (s : Cpu) (count : Word) (a : Addr) : Prop :=
  hasRoom count = true ∧
    ((∃ i : Fin 8, a = stateAddr s 0 + BitVec.ofNat 64 i.val) ∨
     (∃ i : Fin 4, a = slotAddr s count + BitVec.ofNat 64 i.val))

def Run (base : Addr) (s : Cpu) (count : Word) (final : Cpu) : Prop :=
  Retires base (callTrace base s count) s final

def ReferenceClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.regs.rax = 0 ∧ final.mem = referenceMemory s count reset

def ABIClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rdx, .rsi, .rsp] : List GPR) → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.mem = referenceMemory s count reset ∧
    (∀ event ∈ callTrace base s count, ∀ direction p n, (direction, p, n) ∈ event.2 →
      ∀ i : Fin n, InState s (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
        InStack s (p + BitVec.ofNat 64 i.val)) ∧
    (∀ a, ¬ WriteAllowed s count a → final.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ Runs base (path count).length s final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base (path count).length s other → other = final) ∧
    (∀ event ∈ callTrace base s count, event.1 ≠ s.mem.readSize .q s.regs.rsp)

def ConcurrencyClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s count).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base s w.1) →
    ∃ serial, Run base s count serial ∧ serial.mem = referenceMemory s count reset ∧ serial.regs.rax = 0 ∧
      ∃ final, Interleaves base (callTrace base s count) s final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t count reset other,
  Entry base s count reset → Entry base t count other →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run base s count sf ∧ Run base t count tf ∧
    callTrace base s count = callTrace base t count

def DisclosureClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.mem = referenceMemory s count reset ∧
    final.regs.rax = 0 ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov _ _ _ | .bin .cmp .q _ _ | .jcc .ae 12 | .un .inc .q _
  | .bin .xor .d _ _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s count reset, Entry base s count reset →
    ∃ final, Run base s count final ∧ Runs base (path count).length s final ∧
      (callTrace base s count).length = if hasRoom count then 9 else 5

def EffectsClaim : Prop := ∀ base s count reset, Entry base s count reset →
  ∃ final, Run base s count final ∧ final.ms = none ∧ final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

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

end Libp2p.MuxRst.X86_64
