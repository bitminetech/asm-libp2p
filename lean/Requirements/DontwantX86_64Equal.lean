import Models.DontwantX86_64Contract
import Proofs.Baseline

namespace Libp2p.Dontwant.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation Within)

def store (m : Mem) (p v : Val) := m.writeSize .q p v

def expected (s : Cpu) (q : Request) : Mem :=
  s.mem.writeSize .q s.regs.rdx (reference q)

def events (b : Val) (s : Cpu) (q : Request) : List Observation :=
  publicTrace b s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp q

def Run (rights : Rights) (b : Val) (s t : Cpu) (q : Request) : Prop :=
  FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s (events b s q) t

def readable (s : Cpu) (q : Request) (a : Val) : Prop :=
  Region s.regs.rdi q.extent a ∨ Region s.regs.rsi 32 a ∨ Region s.regs.rdx 16 a ∨ Region s.regs.rsp 8 a

def ReferenceClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧ final.regs.rax = 0#64 ∧
    final.mem = expected s q ∧
    Outcome q

def ABIClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧ final.ms = none ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final

def MemoryClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧
    (∀ a, ¬Region s.regs.rdx 8 a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ events b s q, Within (readable s q) (Region s.regs.rdx 8) event

def TerminationClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧
    (events b s q).length ≤ (10 * q.count + 22) * q.entries.length + 20 ∧
    (∀ trace other, FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s trace other →
      other = final ∧ trace = events b s q) ∧
    ∀ event ∈ events b s q, event.pc ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ rights b s q,
  Boundary rights b s q → ∀ slots : List (List Peer),
  slots.length = (events b s q).length + 1 →
  (∀ w ∈ slots.flatten, rights.write w.1 1 ∧ SparesImage b w ∧ ¬Region s.regs.rdx 8 w.1 ∧
      ∀ event ∈ events b s q, Spares w event) →
  ∃ final, Scheduled rights b (s.mem.readSize .q s.regs.rsp) slots (events b s q) s final ∧
    final.regs.rax = 0#64 ∧ final.ms = none ∧
    ∀ p, Region s.regs.rdx 8 p → final.mem.read p = (expected s q).read p

def PublicTraceClaim : Prop := ∀ rights b s t q r,
  Boundary rights b s q → Boundary rights b t r → SameLayout q r →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf r ∧ events b s q = events b t r

def DisclosureClaim : Prop := ∀ rights b s q,
  Boundary rights b s q →
  ∃ final, Run rights b s final q ∧ final.regs.rax = 0#64 ∧
    final.mem = expected s q

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .bin .test .q _ _ | .cmov .e .q _ _
  | .imulr .q _ _ none | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .add .q _ _ | .bin .xor .d _ _
  | .movx .zero .d .b _ _ | .un .inc .q _ | .un .dec .q _ | .lea .q _ _ | .bin .sub .q _ _
  | .jcc .ae _ | .ret | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ rights b s q, Boundary rights b s q →
  ∃ final, Run rights b s final q ∧
    (events b s q).length ≤ (10 * q.count + 22) * q.entries.length + 20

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

end Libp2p.Dontwant.X86_64
