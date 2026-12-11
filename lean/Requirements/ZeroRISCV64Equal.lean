import Models.ZeroRISCV64Contract
import Proofs.Baseline

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Libp2p.Copy.RISCV64 (GPR memoryView IsolatedWrites AccessWithin applyPeerView)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Entry (p : Placement) (base arg dst target : Address) (inputs : List Region)
    (s : Machine) : Prop where
  boundary : Boundary p s base inputs ⟨dst, (readJob p s arg).extent.toNat⟩
  code : InvocationCode p base s
  pc : s.regs.get? .PC = some (sitePC base 0)
  argument : GPR.descriptor.get s = some arg
  destination : GPR.source.get s = some dst
  descriptor : (⟨arg, 24⟩ : Region) ∈ inputs
  descriptorValid : arg.toNat + 24 ≤ 2^64
  descriptorAligned : arg.toNat % 8 = 0
  stateAligned : dst.toNat % 8 = 0
  stateFit : dst.toNat + (readJob p s arg).extent.toNat ≤ 2^64
  separate : (⟨arg, 24⟩ : Region).Disjoint ⟨dst, (readJob p s arg).extent.toNat⟩
  distinct : arg ≠ dst
  isolated : IsolatedWrites p ⟨dst, (readJob p s arg).extent.toNat⟩
  link : s.regs.get? .x1 = some target
  even : Sail.BitVec.access target 0 = 0#1
  outside : ∀ i : Index, sitePC base i ≠ target

def Serial (base arg dst target : Address) (p : Placement) (s t : Machine) : Prop :=
  FirstReturn base target (callSites (readJob p s arg)) s t ∧
  RunAccess base (callSites (readJob p s arg)) (callAccess (readJob p s arg) arg dst) s t

def Expected (p : Placement) (s : Machine) (arg dst : Address) : Nat × Zero.Memory :=
  reference (memoryView p s) dst.toNat (readJob p s arg).toJob

def Status (t : Machine) (n : Nat) : Prop :=
  (GPR.descriptor.get t |>.map BitVec.toNat) = some n

def ABI (target : Address) (s t : Machine) : Prop := t.regs.get? .PC = some target ∧ Kept s t

def ReferenceClaim : Prop :=
  ∀ p base arg dst target inputs s, Entry p base arg dst target inputs s →
    ∃ t, Serial base arg dst target p s t ∧ Status t (Expected p s arg dst).1 ∧
      memoryView p t = (Expected p s arg dst).2 ∧
      (valid (readJob p s arg) = false → t.mem = s.mem)

def ABIClaim : Prop :=
  ∀ p base arg dst target inputs s, Entry p base arg dst target inputs s →
    ∃ t, Serial base arg dst target p s t ∧ ABI target s t

def MemoryClaim : Prop :=
  ∀ p base arg dst target inputs s, Entry p base arg dst target inputs s →
    ∃ t, Serial base arg dst target p s t ∧
      (∀ a ∈ callAccess (readJob p s arg) arg dst,
        AccessWithin inputs ⟨dst, (readJob p s arg).extent.toNat⟩ a) ∧
      (∀ i ∈ callSites (readJob p s arg),
        Span ⟨base, executableExtent⟩ (sitePC base i) 4)

def TerminationClaim : Prop :=
  ∀ p base arg dst target inputs s, Entry p base arg dst target inputs s →
    ∃ t, Serial base arg dst target p s t ∧ t.regs.get? .PC = some target ∧
      (callSites (readJob p s arg)).length ≤ 15 + 5 * (readJob p s arg).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ p base arg dst target inputs s, Entry p base arg dst target inputs s →
    ∀ groups : List (List Peer), groups.length = (callSites (readJob p s arg)).length + 1 →
      SafeBatch p base inputs ⟨dst, (readJob p s arg).extent.toNat⟩ groups.flatten →
      ∃ t events, Scheduled base target groups (callSites (readJob p s arg)) events s t ∧
        events.flatMap Prod.snd = callAccess (readJob p s arg) arg dst ∧ ABI target s t ∧
        Status t (Expected p s arg dst).1 ∧
        memoryView p t = applyPeerView p (Expected p s arg dst).2 groups.flatten

def PublicTraceClaim : Prop :=
  ∀ p base arg dst target inputs s u, Entry p base arg dst target inputs s →
    Entry p base arg dst target inputs u → readJob p s arg = readJob p u arg →
    ∃ t v e f, Observed base (callSites (readJob p s arg)) e s t ∧
      Observed base (callSites (readJob p u arg)) f u v ∧
      e.map Prod.fst = f.map Prod.fst ∧ e.flatMap Prod.snd = f.flatMap Prod.snd

def DisclosureClaim : Prop :=
  ∀ p base arg dst target inputs s, Entry p base arg dst target inputs s →
    ∃ t, Serial base arg dst target p s t ∧ Kept s t ∧
      Status t (Expected p s arg dst).1 ∧ memoryView p t = (Expected p s arg dst).2

def timingSafe (inst : instruction) : Bool :=
  match inst with
  | .LOAD .. | .STORE .. | .RTYPE .. | .ITYPE .. | .BTYPE .. | .JAL .. | .JALR .. => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ p base arg dst target inputs s, Entry p base arg dst target inputs s →
    ∃ t, Serial base arg dst target p s t ∧ ABI target s t ∧
      Frame p ⟨dst, (readJob p s arg).extent.toNat⟩ s t

def requirements : Discv5.Baseline.Requirements where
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

end Libp2p.Zero.RISCV64
