import Models.SeenDeliveredX86_64Contract
import Proofs.Baseline

namespace Libp2p.SeenDelivered.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation Within)

def answer (s : Cpu) (rows : List (BitVec 16)) : Val :=
  membership (s.mem.readSize .q s.regs.rdi) rows

def events (b : Val) (s : Cpu) (rows : List (BitVec 16)) : List Observation :=
  publicTrace b s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp (s.mem.readSize .q s.regs.rdi) rows

def Run (rights : Rights) (b : Val) (s t : Cpu) (rows : List (BitVec 16)) : Prop :=
  FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s (events b s rows) t

def readable (s : Cpu) (a : Val) : Prop :=
  Region s.regs.rdi 16 a ∨ Region s.regs.rsi (2 * capacity) a ∨ Region s.regs.rsp 8 a

def ReferenceClaim : Prop := ∀ rights b s rows,
  Boundary rights b s rows →
  ∃ final, Run rights b s final rows ∧ final.regs.rax = 0#64 ∧
    final.mem.readSize .q s.regs.rdx = answer s rows

def ABIClaim : Prop := ∀ rights b s rows,
  Boundary rights b s rows →
  ∃ final, Run rights b s final rows ∧ final.ms = none ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final

def MemoryClaim : Prop := ∀ rights b s rows,
  Boundary rights b s rows →
  ∃ final, Run rights b s final rows ∧
    (∀ a, ¬Region s.regs.rdx 8 a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ events b s rows, Within (readable s) (Region s.regs.rdx 8) event

def TerminationClaim : Prop := ∀ rights b s rows,
  Boundary rights b s rows →
  ∃ final, Run rights b s final rows ∧
    (events b s rows).length ≤ 8 * rows.length + 11 ∧
    (∀ trace other, FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s trace other →
      other = final ∧ trace = events b s rows) ∧
    ∀ event ∈ events b s rows, event.pc ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ rights b s rows,
  Boundary rights b s rows → ∀ slots : List (List Peer),
  slots.length = (events b s rows).length + 1 →
  (∀ w ∈ slots.flatten, rights.write w.1 1 ∧ SparesImage b w ∧
      ∀ event ∈ events b s rows, Spares w event) →
  ∃ final, Scheduled rights b (s.mem.readSize .q s.regs.rsp) slots (events b s rows) s final ∧
    final.regs.rax = 0#64 ∧ final.ms = none ∧
    final.mem.readSize .q s.regs.rdx = answer s rows

def PublicTraceClaim : Prop := ∀ rights b s t rows,
  Boundary rights b s rows → Boundary rights b t rows →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rdi = t.mem.readSize .q t.regs.rdi →
  ∃ sf tf, Run rights b s sf rows ∧ Run rights b t tf rows ∧
    events b s rows = events b t rows

def DisclosureClaim : Prop := ∀ rights b s rows,
  Boundary rights b s rows →
  ∃ final, Run rights b s final rows ∧ final.regs.rax = 0#64 ∧
    final.mem = s.mem.writeSize .q s.regs.rdx (answer s rows)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .movx .zero .d .w _ _ | .bin .test .q _ _ | .bin .cmp .q _ _
  | .bin .add .q _ _ | .un .dec .q _ | .bin .xor .d _ _ | .ret
  | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ rights b s rows, Boundary rights b s rows →
  ∃ final, Run rights b s final rows ∧
    (events b s rows).length ≤ 8 * rows.length + 11

def EffectsClaim : Prop := ∀ rights b s rows,
  Boundary rights b s rows →
  ∃ final, Run rights b s final rows ∧ final.ms = none ∧ Preserved s final ∧
    final.mem = s.mem.writeSize .q s.regs.rdx (answer s rows)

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

end Libp2p.SeenDelivered.X86_64
