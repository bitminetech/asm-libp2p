import Models.CopyRISCV64Contract

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Entry (p : Placement) (base arg src dst target : Address) (inputs : List Region)
    (s : Machine) : Prop where
  boundary : Boundary p s base inputs ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩
  code : InvocationCode p base s
  pc : s.regs.get? .PC = some (sitePC base 0)
  argument : GPR.descriptor.get s = some arg
  source : GPR.source.get s = some src
  destination : GPR.dest.get s = some dst
  layout : Layout (readCopyJob p s arg).toJob src.toNat dst.toNat
  descriptor : (⟨arg, 48⟩ : Region) ∈ inputs
  descriptorValid : arg.toNat + 48 ≤ 2^64
  descriptorAligned : arg.toNat % 8 = 0
  sourceInput : (⟨src, (readCopyJob p s arg).sourceExtent.toNat⟩ : Region) ∈ inputs
  stateInput : (⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ : Region) ∈ inputs
  isolated : IsolatedWrites p ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩
  link : s.regs.get? .x1 = some target
  even : Sail.BitVec.access target 0 = 0#1
  outside : ∀ i : Index, sitePC base i ≠ target

def Serial (base arg src dst target : Address) (p : Placement) (s t : Machine) : Prop :=
  FirstReturn base target (callTrace (readCopyJob p s arg) src dst) s t ∧
  RunAccess base (callTrace (readCopyJob p s arg) src dst) (callAccess (readCopyJob p s arg) arg src dst) s t

def Expected (p : Placement) (s : Machine) (arg src dst : Address) : Nat × Memory :=
  runJob (memoryView p s) (readCopyJob p s arg).toJob src.toNat dst.toNat

def Status (t : Machine) (n : Nat) : Prop :=
  (GPR.descriptor.get t |>.map BitVec.toNat) = some n

def ABI (target : Address) (s t : Machine) : Prop := t.regs.get? .PC = some target ∧ Kept s t

def ReferenceClaim : Prop :=
  ∀ p base arg src dst target inputs s, Entry p base arg src dst target inputs s →
    ∃ t, Serial base arg src dst target p s t ∧ Status t (Expected p s arg src dst).1 ∧
      memoryView p t = (Expected p s arg src dst).2 ∧
      (resolve (readCopyJob p s arg).toJob src.toNat dst.toNat = none → memoryView p t = memoryView p s)

def ABIClaim : Prop :=
  ∀ p base arg src dst target inputs s, Entry p base arg src dst target inputs s →
    ∃ t, Serial base arg src dst target p s t ∧ ABI target s t

def MemoryClaim : Prop :=
  ∀ p base arg src dst target inputs s, Entry p base arg src dst target inputs s →
    ∃ t, Serial base arg src dst target p s t ∧
      (∀ a ∈ callAccess (readCopyJob p s arg) arg src dst,
        AccessWithin inputs ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ a) ∧
      (∀ i ∈ callTrace (readCopyJob p s arg) src dst,
        Span ⟨base, executableExtent⟩ (sitePC base i) 4)

def TerminationClaim : Prop :=
  ∀ p base arg src dst target inputs s, Entry p base arg src dst target inputs s →
    ∃ t, Serial base arg src dst target p s t ∧ t.regs.get? .PC = some target ∧
      (callTrace (readCopyJob p s arg) src dst).length ≤ 31 + 7 * (readCopyJob p s arg).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ p base arg src dst target inputs s, Entry p base arg src dst target inputs s →
    ∀ groups : List (List Peer), groups.length = (callTrace (readCopyJob p s arg) src dst).length + 1 →
      SafeBatch p base inputs ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ groups.flatten →
      ∃ t events, Scheduled base target groups (callTrace (readCopyJob p s arg) src dst) events s t ∧
        events.flatMap Prod.snd = callAccess (readCopyJob p s arg) arg src dst ∧ ABI target s t ∧
        Status t (Expected p s arg src dst).1 ∧
        memoryView p t = applyPeerView p (Expected p s arg src dst).2 groups.flatten

def PublicTraceClaim : Prop :=
  ∀ p base arg src dst target inputs s u, Entry p base arg src dst target inputs s →
    Entry p base arg src dst target inputs u → readCopyJob p s arg = readCopyJob p u arg →
    ∃ t v e f, Observed base (callTrace (readCopyJob p s arg) src dst) e s t ∧
      Observed base (callTrace (readCopyJob p u arg) src dst) f u v ∧
      e.map Prod.fst = f.map Prod.fst ∧ e.flatMap Prod.snd = f.flatMap Prod.snd

def DisclosureClaim : Prop :=
  ∀ p base arg src dst target inputs s, Entry p base arg src dst target inputs s →
    ∃ t, Serial base arg src dst target p s t ∧ Kept s t ∧
      Status t (Expected p s arg src dst).1 ∧ memoryView p t = (Expected p s arg src dst).2

def timingSafe (inst : instruction) : Bool :=
  match inst with
  | .LOAD .. | .STORE .. | .RTYPE .. | .ITYPE .. | .BTYPE .. | .JAL .. | .JALR .. => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ p base arg src dst target inputs s, Entry p base arg src dst target inputs s →
    ∃ t, Serial base arg src dst target p s t ∧ ABI target s t ∧
      Frame p ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ s t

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

end Libp2p.Copy.RISCV64
