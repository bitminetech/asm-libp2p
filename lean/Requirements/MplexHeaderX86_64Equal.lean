import Reference.MplexHeader
import Proofs.MplexHeaderX86_64Concurrency
import Requirements.VarintPutX86_64

namespace Libp2p.MplexHeader.X86_64

variable [placement : Placement]

open X86 Discv5.Baseline
open Libp2p.VarintPut.X86_64 (applyStateWrites Observation)

def OutputMatches (s u : Cpu) : Prop :=
  MplexHeader.Output u.mem.read s.regs.rsi (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
    (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 8#64)))

def ABI (s u : Cpu) : Prop :=
  u.rip = s.mem.readSize .q s.regs.rsp ∧ u.regs.rsp = s.regs.rsp + 8#64 ∧
  privateAbi u.regs = privateAbi s.regs ∧ u.ms = none

def ReferenceClaim : Prop := MplexHeader.WireClaim ∧ ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.regs.rax = 0 ∧ OutputMatches s u

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ ABI s u ∧ VarintPut.X86_64.ambient u = VarintPut.X86_64.ambient s

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧
    (∀ a, ¬MayWrite s a → u.mem.read a = s.mem.read a) ∧ ∀ e ∈ publicTrace base s, VarintPut.X86_64.Within (MayRead s) (MayWrite s) e

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ (publicTrace base s).length ≤ 181 ∧ u.rip = s.mem.readSize .q s.regs.rsp ∧
    (∀ e ∈ publicTrace base s, e.pc ≠ s.mem.readSize .q s.regs.rsp)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List ((Val) × BitVec 8)), slots.length = (publicTrace base s).length →
    (∀ w ∈ slots.flatten, PeerLoan base s w.1) →
    ∃ u, Interleaves base s (publicTrace base s) slots u ∧ u.regs.rax = 0 ∧ ABI s u ∧
      VarintPut.X86_64.ambient u = VarintPut.X86_64.ambient s ∧ OutputMatches s u ∧
      ∀ a, ¬MayWrite s a → u.mem.read a = (applyStateWrites s slots.flatten).mem.read a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  s.mem.readSize .q s.regs.rdi = t.mem.readSize .q t.regs.rdi →
  s.mem.readSize .q (s.regs.rdi + 8#64) = t.mem.readSize .q (t.regs.rdi + 8#64) →
  ∃ u v, Retires base s (publicTrace base s) u ∧ Retires base t (publicTrace base t) v ∧
    publicTrace base s = publicTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.regs.rax = 0 ∧ OutputMatches s u ∧
    VarintPut.X86_64.ambient u = VarintPut.X86_64.ambient s ∧ ∀ a, ¬MayWrite s a → u.mem.read a = s.mem.read a

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .add .q (.reg _) (.imm _) | .bin .sub .q (.reg _) (.imm _)
  | .mov .q (.reg _) (.mem _) | .mov .q (.mem _) (.reg _)
  | .call (.rel _) => true
  | _ => VarintPut.X86_64.timingSafe i

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  VarintPut.X86_64.instructions.all VarintPut.X86_64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ VarintPut.X86_64.ambient u = VarintPut.X86_64.ambient s

def placedRequirements : Requirements where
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

def requirements : Requirements := @placedRequirements fixedPlacement

def PlacementClaim : Prop := ∀ p : Placement, Equal (@placedRequirements p)

end Libp2p.MplexHeader.X86_64
