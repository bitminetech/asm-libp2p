import Reference.ActionReserve
import Models.ShellEventX86_64Contract
import Proofs.Baseline

namespace Libp2p.ActionReserve.X86_64
open Libp2p.ShellEvent (Fits SameLayout newCount)
open Libp2p.ShellEvent.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation Within)

def store (m : Mem) (p v : Val) := m.writeSize .q p v

def expected (s : Cpu) (q : Request) : Mem :=
  appendRecord store s.regs.rdi q s.mem

def events (b : Val) (s : Cpu) (q : Request) : List Observation :=
  publicTrace b s.regs.rdi s.regs.rsi s.regs.rsp q

def Run (rights : Rights) (b : Val) (s t : Cpu) (q : Request) : Prop :=
  FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s (events b s q) t

def readable (s : Cpu) (extent : Nat) (a : Val) : Prop :=
  Region s.regs.rdi extent a ∨ Region s.regs.rsi 16 a ∨ Region s.regs.rsp 8 a

def ReferenceClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧ final.regs.rax = status q ∧
    final.mem = expected s q ∧
    (status q = 0 ↔ Fits q) ∧ (Fits q → q.offset + newCount q ≤ q.extent ∧ newCount q % 8 = 0)

def ABIClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧ final.ms = none ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final

def MemoryClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧
    (∀ a, ¬Region s.regs.rdi q.extent a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ events b s q, Within (readable s q.extent) (Region s.regs.rdi q.extent) event

def TerminationClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧
    (events b s q).length ≤ 5 * q.words + 19 ∧
    (∀ trace other, FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s trace other →
      other = final ∧ trace = events b s q) ∧
    ∀ event ∈ events b s q, event.pc ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ rights b s q,
  Boundary rights b s q → ∀ slots : List (List Peer),
  slots.length = (events b s q).length + 1 →
  (∀ w ∈ slots.flatten, rights.write w.1 1 ∧ SparesImage b w ∧ ¬Region s.regs.rdi q.extent w.1 ∧
      ∀ event ∈ events b s q, Spares w event) →
  ∃ final, Scheduled rights b (s.mem.readSize .q s.regs.rsp) slots (events b s q) s final ∧
    final.regs.rax = status q ∧ final.ms = none ∧
    ∀ p, Region s.regs.rdi q.extent p → final.mem.read p = (expected s q).read p

def PublicTraceClaim : Prop := ∀ rights b s t q r,
  Boundary rights b s q → Boundary rights b t r → SameLayout q r →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf r ∧ events b s q = events b t r

def DisclosureClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧ final.regs.rax = status q ∧
    final.mem = expected s q

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .add .q _ _ | .bin .xor .d _ _
  | .ret | .bin .sub .q _ _ | .jmp (.rel _) | .jcc .e _ | .jcc .b _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ rights b s q, Boundary rights b s q →
  ∃ final, Run rights b s final q ∧
    (events b s q).length ≤ 5 * q.words + 19

def EffectsClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧ final.ms = none ∧ Preserved s final ∧
    final.mem = expected s q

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

end Libp2p.ActionReserve.X86_64
