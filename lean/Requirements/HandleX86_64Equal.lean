import Requirements.HandleX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.Handle.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq)

/-- Architectural execution of the linked leaf from the checked entry state. -/
def Run (base : Val) (s : Cpu) (pick : Selection extent) (final : Cpu) : Prop :=
  Retires base (trace base s pick) s final

def ReferenceClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    final.regs.rax = 0 ∧ final.mem = referenceMemory s pick ∧
    final.mem.readSize .q s.regs.rdx = result s pick

def ABIClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    (∀ a, ¬ InBytes a s.regs.rdx 8 → final.mem.read a = s.mem.read a) ∧
    (∀ event ∈ trace base s pick, ∀ address n write,
      (write, address, n) ∈ event.2 →
      if write then n = 8 ∧ address = s.regs.rdx
      else (n = 8 ∧ (address = s.regs.rsi ∨ address = s.regs.rsi + 8 ∨
        address = s.regs.rsi + 16 ∨ address = s.regs.rsp)) ∨
        (n = 4 ∧ ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
          address = s.regs.rdi + BitVec.ofNat 64 offset))


def TerminationClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ event ∈ trace base s pick, event.1 ≠ s.mem.readSize .q s.regs.rsp) ∧
    ∀ other, Run base s pick other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∀ slots : List (List (Val × BitVec 8)),
    slots.length = (trace base s pick).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ trace base s pick, ∀ address n write,
      (write, address, n) ∈ event.2 →
      ∀ i : Fin n, address + BitVec.ofNat 64 i.val ≠ w.1) →
    ∃ serial, Run base s pick serial ∧ serial.mem = referenceMemory s pick ∧
      ∃ final, Interleaves base (trace base s pick) s final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t extent pick,
  Entry base s extent pick → Entry base t extent pick →
  s.regs.rdi = t.regs.rdi →
  s.regs.rsi = t.regs.rsi →
  s.regs.rdx = t.regs.rdx →
  s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run base s pick sf ∧ Run base t pick tf ∧ trace base s pick = trace base t pick

def DisclosureClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    final.regs.rax = 0 ∧ final.mem = referenceMemory s pick ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool := match i.op with
  | .mov _ _ _ | .bin _ _ _ _ | .imulr _ _ _ _ | .jcc _ _ | .ret => true
  | .shift _ _ _ _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s extent pick, Entry base s extent pick →
    ∃ final, Run base s pick final ∧
      (trace base s pick).length = 12

def EffectsClaim : Prop := ∀ base s extent pick, Entry base s extent pick →
  ∃ final, Run base s pick final ∧
    final.oracle.bits = s.oracle.bits ∧ ambient final = ambient s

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

end Libp2p.Handle.X86_64
