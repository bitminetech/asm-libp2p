import Reference.MplexHeader
import Proofs.MplexHeaderARM64Concurrency
import Requirements.VarintPutARM64

namespace Libp2p.MplexHeader.ARM64

variable [placement : Placement]

open Arm64 Discv5.Baseline
open Libp2p.VarintLength.ARM64 (applyStateWrites)

def OutputMatches (s u : State) : Prop :=
  MplexHeader.Output u.mem.read8 (s.readReg64 .x1) (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64)))

def ABI (s u : State) : Prop :=
  u.pc = s.readReg64 .lr ∧ u.sp = s.sp ∧
  u.readReg64 .x29 = s.readReg64 .x29 ∧ u.readReg64 .lr = s.readReg64 .lr ∧
  (∀ r, ProtectedReg r → u.readReg64 r = s.readReg64 r) ∧ u.status = s.status

def ReferenceClaim : Prop := MplexHeader.WireClaim ∧ ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.readReg64 .x0 = 0 ∧ OutputMatches s u

def ABIClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ ABI s u ∧ noStackAmbient u = noStackAmbient s

def MemoryClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧
    (∀ a, ¬MayWrite s a → u.mem.cells a = s.mem.cells a) ∧ ∀ e ∈ publicTrace base s, Within base s e

def TerminationClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ (publicTrace base s).length ≤ 140 ∧ u.pc = s.readReg64 .lr ∧
    (∀ e ∈ publicTrace base s, e.1 ≠ s.readReg64 .lr)

def ConcurrencyClaim : Prop := ∀ base s, Entry base s →
  ∀ slots : List (List ((BitVec 64) × BitVec 8)), slots.length = (publicTrace base s).length →
    (∀ w ∈ slots.flatten, PeerLoan base s w.1) →
    ∃ u, Interleaves base s (publicTrace base s) slots u ∧ u.readReg64 .x0 = 0 ∧ ABI s u ∧
      noStackAmbient u = noStackAmbient s ∧ OutputMatches s u ∧
      ∀ a, ¬MayWrite s a → u.mem.cells a = (applyStateWrites s slots.flatten).mem.cells a

def PublicTraceClaim : Prop := ∀ base s t, Entry base s → Entry base t →
  s.readReg64 .x0 = t.readReg64 .x0 → s.readReg64 .x1 = t.readReg64 .x1 → s.sp = t.sp →
  s.mem.read64 (s.readReg64 .x0) = t.mem.read64 (t.readReg64 .x0) →
  s.mem.read64 (s.readReg64 .x0 + 8#64) = t.mem.read64 (t.readReg64 .x0 + 8#64) →
  ∃ u v, Retires base s (publicTrace base s) u ∧ Retires base t (publicTrace base t) v ∧
    publicTrace base s = publicTrace base t

def DisclosureClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.readReg64 .x0 = 0 ∧ OutputMatches s u ∧
    noStackAmbient u = noStackAmbient s ∧ ∀ a, ¬MayWrite s a → u.mem.cells a = s.mem.cells a

def timingSafe : Instr → Bool
  | .stp .W64 _ _ (.PreIndex _ _) | .ldp .W64 false _ _ (.PostIndex _ _)
  | .ldp .W64 false _ _ (.Offset _ _) | .bl _ => true
  | i => VarintPut.ARM64.timingSafe i

def TimingClaim : Prop := instructions.all timingSafe = true ∧
  VarintPut.ARM64.instructions.all VarintPut.ARM64.timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ noStackAmbient u = noStackAmbient s

def placedRequirements : Requirements where
  image := arm64Image words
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

end Libp2p.MplexHeader.ARM64
