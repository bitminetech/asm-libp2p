import Models.PeerConnsX86_64Contract
import Proofs.Baseline

namespace Libp2p.PeerConns.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation Within)

def answer (s : Cpu) (rows : List Entry) : Val :=
  BitVec.ofNat 64 (reference (s.mem.readSize .q s.regs.rsi) rows)

def events (b : Val) (s : Cpu) (table : Nat) (rows : List Entry) : List Observation :=
  publicTrace b s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp (s.mem.readSize .q s.regs.rsi) table rows

def Run (rights : Rights) (b : Val) (s t : Cpu) (table : Nat) (rows : List Entry) : Prop :=
  FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s (events b s table rows) t

def readable (s : Cpu) (extent : Nat) (a : Val) : Prop :=
  Region s.regs.rdi extent a ∨ Region s.regs.rsi 8 a ∨ Region s.regs.rsp 8 a

def ReferenceClaim : Prop := ∀ rights b s extent table rows,
  Boundary rights b s extent table rows →
  ∃ final, Run rights b s final table rows ∧ final.regs.rax = 0#64 ∧
    final.mem.readSize .q s.regs.rdx = answer s rows

def ABIClaim : Prop := ∀ rights b s extent table rows,
  Boundary rights b s extent table rows →
  ∃ final, Run rights b s final table rows ∧ final.ms = none ∧
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final

def MemoryClaim : Prop := ∀ rights b s extent table rows,
  Boundary rights b s extent table rows →
  ∃ final, Run rights b s final table rows ∧
    (∀ a, ¬Region s.regs.rdx 8 a → final.mem.read a = s.mem.read a) ∧
    ∀ event ∈ events b s table rows, Within (readable s extent) (Region s.regs.rdx 8) event

def TerminationClaim : Prop := ∀ rights b s extent table rows,
  Boundary rights b s extent table rows →
  ∃ final, Run rights b s final table rows ∧
    (events b s table rows).length ≤ 10 * rows.length + 9 ∧
    (∀ trace other, FirstReturn rights b (s.mem.readSize .q s.regs.rsp) s trace other →
      other = final ∧ trace = events b s table rows) ∧
    ∀ event ∈ events b s table rows, event.pc ≠ s.mem.readSize .q s.regs.rsp

def ConcurrencyClaim : Prop := ∀ rights b s extent table rows,
  Boundary rights b s extent table rows → ∀ slots : List (List Peer),
  slots.length = (events b s table rows).length + 1 →
  (∀ w ∈ slots.flatten, rights.write w.1 1 ∧ SparesImage b w ∧
      ∀ event ∈ events b s table rows, Spares w event) →
  ∃ final, Scheduled rights b (s.mem.readSize .q s.regs.rsp) slots (events b s table rows) s final ∧
    final.regs.rax = 0#64 ∧ final.ms = none ∧
    final.mem.readSize .q s.regs.rdx = answer s rows

def PublicTraceClaim : Prop := ∀ rights b s t extent table rows,
  Boundary rights b s extent table rows → Boundary rights b t extent table rows →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rsi = t.mem.readSize .q t.regs.rsi →
  ∃ sf tf, Run rights b s sf table rows ∧ Run rights b t tf table rows ∧
    events b s table rows = events b t table rows

def DisclosureClaim : Prop := ∀ rights b s extent table rows,
  Boundary rights b s extent table rows →
  ∃ final, Run rights b s final table rows ∧ final.regs.rax = 0#64 ∧
    final.mem = s.mem.writeSize .q s.regs.rdx (answer s rows)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .test .q _ _ | .bin .cmp .q _ _ | .bin .cmp .d _ _
  | .bin .add .q _ _ | .un .inc .q _ | .un .dec .q _ | .bin .xor .d _ _ | .ret
  | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  ∀ rights b s extent table rows, Boundary rights b s extent table rows →
  ∃ final, Run rights b s final table rows ∧
    (events b s table rows).length ≤ 10 * rows.length + 9

def EffectsClaim : Prop := ∀ rights b s extent table rows,
  Boundary rights b s extent table rows →
  ∃ final, Run rights b s final table rows ∧ final.ms = none ∧ Preserved s final ∧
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

end Libp2p.PeerConns.X86_64
