import Proofs.ByteComparisonRISCV64Trace
import Proofs.Baseline

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline
open Libp2p.Copy.RISCV64 (applyPeers)

def Serial (p : Placement) (base job left right out sp ra : Address) (s u : Machine) : Prop :=
  Observed p base job left right out ra (publicTrace base job left right out sp (readJob p s job)) s u

def ReferenceClaim : Prop :=
  ∀ p base job left right out sp ra inputs s, Entry p base job left right out sp ra inputs s →
  ∃ u, Serial p base job left right out sp ra s u ∧ Result p base job left right out sp ra s u

def ABIClaim : Prop :=
  ∀ p base job left right out sp ra inputs s, Entry p base job left right out sp ra inputs s →
  ∃ u, Serial p base job left right out sp ra s u ∧ ABI p sp ra s u

def MemoryClaim : Prop :=
  ∀ p base job left right out sp ra inputs s, Entry p base job left right out sp ra inputs s →
  ∃ u, Serial p base job left right out sp ra s u ∧ Frame p (writeRegions sp out) s u ∧
    ObservationsWithin base job sp out inputs (publicTrace base job left right out sp (readJob p s job))

def TerminationClaim : Prop :=
  ∀ p base job left right out sp ra inputs s, Entry p base job left right out sp ra inputs s →
  ∃ u, Serial p base job left right out sp ra s u ∧ u.regs.get? .PC = some ra ∧
    (publicTrace base job left right out sp (readJob p s job)).length ≤
      33 + 9 * (readJob p s job).leaf.count.toNat

def ConcurrencyClaim : Prop :=
  ∀ p base job left right out sp ra inputs s, Entry p base job left right out sp ra inputs s →
  let events := publicTrace base job left right out sp (readJob p s job)
  ∀ groups : List (List Peer), groups.length = events.length + 1 →
    SafeBatch p base (protectedRegions job sp out inputs) groups.flatten →
    ∃ u, Serial p base job left right out sp ra s u ∧ Result p base job left right out sp ra s u ∧
      ABI p sp ra s (applyPeers u groups.flatten) ∧
      Scheduled p base ra groups events s (applyPeers u groups.flatten)

def PublicTraceClaim : Prop :=
  ∀ p base job left right out sp ra inputs s t, Entry p base job left right out sp ra inputs s →
    Entry p base job left right out sp ra inputs t → readJob p s job = readJob p t job →
    ∃ u v events, Observed p base job left right out ra events s u ∧ Observed p base job left right out ra events t v

def DisclosureClaim : Prop :=
  ∀ p base job left right out sp ra inputs s, Entry p base job left right out sp ra inputs s →
  ∃ u, Serial p base job left right out sp ra s u ∧ ABI p sp ra s u ∧ Result p base job left right out sp ra s u ∧
    MatchedCleared p job left right s u

def EffectsClaim : Prop :=
  ∀ p base job left right out sp ra inputs s, Entry p base job left right out sp ra inputs s →
  ∃ u, Serial p base job left right out sp ra s u ∧ ABI p sp ra s u ∧ Frame p (writeRegions sp out) s u

def TimingClaim : Prop :=
  sites.all (fun s => ByteEquality.RISCV64.timingSafe s.scalar) = true ∧
    ByteEquality.RISCV64.sites.all (fun s => ByteEquality.RISCV64.timingSafe s.scalar) = true ∧ TerminationClaim

def requirements : Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.ByteComparison.RISCV64
