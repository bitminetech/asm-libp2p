import Requirements.QEventX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.QEvent.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq)

def InState (s : Cpu) (b : Reservation) (a : Addr) : Prop :=
  ∃ i < b.header.size.toNat, a = stateAddr s i

def InWord (a start : Addr) : Prop :=
  ∃ i : Fin 8, a = start + BitVec.ofNat 64 i.val

def InInput (s : Cpu) (a : Addr) : Prop :=
  InWord a (inputAddr s) ∨ InWord a (inputAddr s + 8)

def InStack (s : Cpu) (a : Addr) : Prop := InWord a s.regs.rsp

def WriteAllowed (s : Cpu) (b : Reservation) (a : Addr) : Prop :=
  b.enough ∧ (InWord a (stateAddr s 16) ∨ InWord a (stateAddr s b.last) ∨
    InWord a (appendAddress s b) ∨ InWord a (stateAddr s (b.offset + 8)) ∨
    InWord a (outputAddr s))

def Protected (base : Addr) (s : Cpu) (b : Reservation) (a : Addr) : Prop :=
  (∃ i : Fin image.length, a = base + BitVec.ofNat 64 i.val) ∨
  InState s b a ∨ InInput s a ∨ InStack s a ∨ InWord a (outputAddr s)

def Run (base : Addr) (s : Cpu) (b : Reservation) (final : Cpu) : Prop :=
  Retires base (callTrace base s b) s final

def ReferenceClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.regs.rax = status b ∧ final.mem = referenceMemory s b

def ABIClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
    ∀ r : GPR, ¬ (r = .rax ∨ r = .rcx ∨ r = .rsi ∨ r = .r8 ∨ r = .r9 ∨ r = .r10 ∨ r = .rsp) → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    (∀ event ∈ callTrace base s b, ∀ direction p n, (direction, p, n) ∈ event.2 →
      ∀ i : Fin n, InState s b (p + BitVec.ofNat 64 i.val) ∨ InInput s (p + BitVec.ofNat 64 i.val) ∨
        InStack s (p + BitVec.ofNat 64 i.val) ∨ WriteAllowed s b (p + BitVec.ofNat 64 i.val)) ∧
    (∀ a, ¬ WriteAllowed s b a → final.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ Runs base (path b).length s final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ other, Runs base (path b).length s other → other = final) ∧
    (∀ event ∈ callTrace base s b, event.1 ≠ s.mem.readSize .q s.regs.rsp)

def ConcurrencyClaim : Prop := ∀ base s b, Entry base s b →
  ∀ slots : List (List (Addr × BitVec 8)), slots.length = (callTrace base s b).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ¬ Protected base s b w.1) →
    ∃ serial, Run base s b serial ∧ serial.mem = referenceMemory s b ∧ serial.regs.rax = status b ∧
      ∃ final, Interleaves base (callTrace base s b) s final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t b c, Entry base s b → Entry base t c →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  s.regs.rdx = t.regs.rdx → b.header.size = c.header.size → b.header.count = c.header.count →
  b.request.size = c.request.size →
  ∃ sf tf, Run base s b sf ∧ Run base t c tf ∧ callTrace base s b = callTrace base t c

def DisclosureClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.mem = referenceMemory s b ∧
    final.regs.rax = status b ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov _ _ _ | .bin .cmp .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _
  | .jcc .b _ | .lea .q _ _
  | .bin .xor .d _ _ | .ret => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s b, Entry base s b →
    ∃ final, Run base s b final ∧ Runs base (path b).length s final ∧
      (callTrace base s b).length ≤ 20

def EffectsClaim : Prop := ∀ base s b, Entry base s b →
  ∃ final, Run base s b final ∧ final.ms = none ∧ final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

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

end Libp2p.QEvent.X86_64
