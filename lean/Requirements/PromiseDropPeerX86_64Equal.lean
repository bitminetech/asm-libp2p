import Models.PromiseDropPeerX86_64Contract
import Proofs.Baseline

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Region Within)

def Run (r : Rights) (b : Val) (s : Cpu) (o : Nat) (t : Cpu) :=
  FirstReturn r b (caller s) s (events b s o) t

def Matches (s : Cpu) (o : Nat) (t : Cpu) : Prop :=
  t.regs.rax = status ∧ t.ms = none ∧ t.mem = sweep s.mem (peer s) (table s o) capacity s.mem ∧
  ∀ i < capacity, let a := record (table s o) i
    t.mem.readSize .q a = afterDeparture (peer s) (s.mem.readSize .q a)

def ReferenceClaim : Prop := ∀ r b s n o, Boundary r b s n o → ∃ t, Run r b s o t ∧ Matches s o t

def ABIClaim : Prop := ∀ r b s n o, Boundary r b s n o → ∃ t, Run r b s o t ∧
  t.rip = caller s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ Preserved s t

def Field (s : Cpu) (o : Nat) (a : Val) := ∃ i < capacity, Region (record (table s o) i) 8 a
def Readable (s : Cpu) (n : Nat) (a : Val) :=
  Region s.regs.rdi n a ∨ Region s.regs.rsi 8 a ∨ Region s.regs.rsp 8 a

def MemoryClaim : Prop := ∀ r b s n o, Boundary r b s n o → ∃ t, Run r b s o t ∧
  (∀ e ∈ events b s o, Within (Readable s n) (Field s o) e) ∧
  (∀ a, Field s o a → Region s.regs.rdi n a) ∧ (∀ a, ¬Field s o a → t.mem.read a = s.mem.read a)

def TerminationClaim : Prop := ∀ r b s n o, Boundary r b s n o → ∃ t, Run r b s o t ∧
  (events b s o).length ≤ 8 * capacity + 8 ∧ t.rip = caller s ∧
  (∀ trace other, FirstReturn r b (caller s) s trace other → other = t ∧ trace = events b s o) ∧
  (∀ e ∈ events b s o, e.pc ≠ caller s)

def ConcurrencyClaim : Prop := ∀ r b s n o, Boundary r b s n o →
  ∀ slots : List (List Peer), slots.length = (events b s o).length + 1 →
  (∀ w ∈ slots.flatten, r.write w.1 1 ∧ SparesImage b w ∧ ¬Readable s n w.1 ∧
    ∀ ev ∈ events b s o, Spares w ev) →
  ∃ t u, Run r b s o t ∧ Matches s o t ∧ Scheduled r b (caller s) slots (events b s o) s u ∧
    u = {applyWrites t slots.flatten with mem := u.mem} ∧
    (∀ a, u.mem.read a = (applyWrites t slots.flatten).mem.read a) ∧
    (∀ a, Readable s n a → u.mem.read a = t.mem.read a)

def PublicTraceClaim : Prop := ∀ r b s t n o, Boundary r b s n o → Boundary r b t n o →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  (∀ i < capacity, s.mem.readSize .q (record (table s o) i) = peer s ↔
                    t.mem.readSize .q (record (table t o) i) = peer t) →
  ∃ u v, Run r b s o u ∧ Run r b t o v ∧ events b s o = events b t o

def DisclosureClaim : Prop := ∀ r b s n o, Boundary r b s n o →
  ∃ t, Run r b s o t ∧ Matches s o t ∧ Preserved s t

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .bin .test .q _ _ | .bin .cmp .q _ _
  | .bin .add .q _ _ | .un .dec .q _ | .bin .xor .d _ _ | .ret
  | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ r b s n o, Boundary r b s n o →
  ∃ t, Run r b s o t ∧ Preserved s t ∧ t.ms = none ∧ t.mem = sweep s.mem (peer s) (table s o) capacity s.mem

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

end Libp2p.PromiseDropPeer.X86_64
