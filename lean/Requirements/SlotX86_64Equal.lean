import Requirements.SlotX86_64
import Models.VarintLengthX86_64Trace
import Proofs.Baseline

namespace Libp2p.Slot.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq)

/-- Architectural execution of the linked leaf from the checked entry state. -/
def Run (base : Val) (s : Cpu) (table : Table) (final : Cpu) : Prop :=
  Retires base (trace base s table) s final

def ReferenceClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.regs.rax = 0 ∧ final.mem = referenceMemory s table ∧
    final.mem.readSize .q s.regs.rcx = result s table

def ABIClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧
    ∀ r : GPR, r ∉ ([.rax, .r8, .r9, .r10, .rsp] : List GPR) → final.regs.get r = s.regs.get r

def MemoryClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    (∀ a, ¬ InBytes a s.regs.rcx 8 → final.mem.read a = s.mem.read a) ∧
    (∀ event ∈ trace base s table, ∀ address n write,
      (write, address, n) ∈ event.2 →
      n = 8 ∧ (if write then address = s.regs.rcx else
        address = s.regs.rdx ∨ address = s.regs.rsi ∨
        address = s.regs.rsi + 8 ∨ address = s.regs.rsi + 16 ∨ address = s.regs.rsp ∨
        ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
          address = s.regs.rdi + BitVec.ofNat 64 offset))

def TerminationClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ event ∈ trace base s table, event.1 ≠ s.mem.readSize .q s.regs.rsp) ∧
    ∀ other, Run base s table other → other = final

def ConcurrencyClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∀ slots : List (List (Val × BitVec 8)),
    slots.length = (trace base s table).length + 1 →
    (∀ w ∈ slots.flatten, canonical w.1 = true ∧ ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1) →
    (∀ w ∈ slots.flatten, ∀ event ∈ trace base s table, ∀ address n write,
      (write, address, n) ∈ event.2 →
      ∀ i : Fin n, address + BitVec.ofNat 64 i.val ≠ w.1) →
    ∃ serial, Run base s table serial ∧ serial.mem = referenceMemory s table ∧
      ∃ final, Interleaves base (trace base s table) s final ∧ StateEq (applyStateWrites serial slots.flatten) final

def PublicTraceClaim : Prop := ∀ base s t extent table,
  Entry base s extent table → Entry base t extent table →
  s.regs.rdi = t.regs.rdi →
  s.regs.rsi = t.regs.rsi →
  s.regs.rdx = t.regs.rdx →
  s.regs.rcx = t.regs.rcx → s.regs.rsp = t.regs.rsp →
  handle s = handle t →
  (low32 (handle s) < countWord table → header s table = header t table) →
  ∃ sf tf, Run base s table sf ∧ Run base t table tf ∧ trace base s table = trace base t table

def DisclosureClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
    final.regs.rax = 0 ∧ final.mem = referenceMemory s table ∧ ambient final = ambient s

def timingSafe (i : Instr) : Bool := match i.op with
  | .mov _ _ _ | .bin _ _ _ _ | .imulr _ _ _ _ | .jcc _ _ | .ret => true
  | .shift _ _ _ _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ base s extent table, Entry base s extent table →
    ∃ final, Run base s table final ∧
      (trace base s table).length =
        if low32 (handle s) < countWord table then
          if low32 (header s table) = high32 (handle s) then
            if high32 (header s table) = 0 then 16 else 17
          else 14
        else 8

def EffectsClaim : Prop := ∀ base s extent table, Entry base s extent table →
  ∃ final, Run base s table final ∧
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

end Libp2p.Slot.X86_64
