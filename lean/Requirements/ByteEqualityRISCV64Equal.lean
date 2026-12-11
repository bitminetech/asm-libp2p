import Models.ByteEqualityRISCV64Contract
import Proofs.Baseline

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word AccessWithin applyPeers)
open Libp2p.VarintPut.RISCV64 (patchWord)

structure Entry (p : Placement) (base job left right out target : Address) (inputs : List Region)
    (s : Machine) : Prop where
  boundary : Boundary p s base inputs ⟨out, 8⟩
  code : InvocationCode p base s
  pc : s.regs.get? .PC = some (sitePC base 0)
  jobArgument : GPR.descriptor.get s = some job
  leftArgument : GPR.source.get s = some left
  rightArgument : GPR.dest.get s = some right
  outputArgument : s.regs.get? .x13 = some out
  jobRegion : (⟨job, 40⟩ : Region) ∈ inputs
  leftRegion : (⟨left, (readJob p s job).leftExtent.toNat⟩ : Region) ∈ inputs
  rightRegion : (⟨right, (readJob p s job).rightExtent.toNat⟩ : Region) ∈ inputs
  jobFits : job.toNat + 40 ≤ 2 ^ 64
  leftFits : left.toNat + (readJob p s job).leftExtent.toNat ≤ 2 ^ 64
  rightFits : right.toNat + (readJob p s job).rightExtent.toNat ≤ 2 ^ 64
  outputFits : out.toNat + 8 ≤ 2 ^ 64
  jobAligned : job.toNat % 8 = 0
  leftAligned : left.toNat % 8 = 0
  rightAligned : right.toNat % 8 = 0
  outputAligned : out.toNat % 8 = 0
  separateOutput : ∀ a, (⟨out, 8⟩ : Region).Contains a →
    ∀ r ∈ inputs, ∀ b, r.Contains b → p.physical a ≠ p.physical b
  link : s.regs.get? .x1 = some target
  even : Sail.BitVec.access target 0 = 0#1
  outside : ∀ i : Index, sitePC base i ≠ target

def snapshot (p : Placement) (s : Machine) (base : Address) (n : Nat) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin n => UInt8.ofBitVec (byteAt p s base i.val))⟩

theorem snapshot_size (p : Placement) (s : Machine) (base : Address) (n : Nat) :
    (snapshot p s base n).size = n := by simp [snapshot, ByteArray.size]

def outcomeOf (p : Placement) (s : Machine) (left right : Address) (j : Descriptor) : Option Bool :=
  evaluate j.toJob (snapshot p s left j.leftExtent.toNat) (snapshot p s right j.rightExtent.toNat)
    (snapshot_size p s left j.leftExtent.toNat) (snapshot_size p s right j.rightExtent.toNat)

def outcome (p : Placement) (s : Machine) (job left right : Address) : Option Bool :=
  outcomeOf p s left right (readJob p s job)

def expectedStatus (result : Option Bool) : Word := if result.isSome then 0 else 1

def expectedMemory (p : Placement) (s : Machine) (out : Address) (result : Option Bool) :=
  match result with
  | none => s.mem
  | some equal => (patchWord s (p.physical out) (if equal then 1 else 0)).mem

def Serial (p : Placement) (base job left right out target : Address) (s t : Machine) : Prop :=
  let j := readJob p s job
  FirstReturn base target (callSites j) s t ∧
    Observed base (callSites j) (callEvents base job left right out j) s t

def ABI (target : Address) (s t : Machine) : Prop := t.regs.get? .PC = some target ∧ Kept s t

def Result (p : Placement) (job left right out : Address) (s t : Machine) : Prop :=
  let r := outcome p s job left right
  GPR.descriptor.get t = some (expectedStatus r) ∧ t.mem = expectedMemory p s out r

def Cleared (t : Machine) : Prop :=
  GPR.count.get t = some 0 ∧ GPR.destOffset.get t = some 0 ∧ GPR.mode.get t = some 0

def ReferenceClaim : Prop :=
  ∀ p base job left right out target inputs s, Entry p base job left right out target inputs s →
    ∃ t, Serial p base job left right out target s t ∧ Result p job left right out s t

def ABIClaim : Prop :=
  ∀ p base job left right out target inputs s, Entry p base job left right out target inputs s →
    ∃ t, Serial p base job left right out target s t ∧ ABI target s t

def MemoryClaim : Prop :=
  ∀ p base job left right out target inputs s, Entry p base job left right out target inputs s →
    ∃ t, Serial p base job left right out target s t ∧
      (∀ a ∈ (callEvents base job left right out (readJob p s job)).flatMap Prod.snd,
        AccessWithin inputs ⟨out, 8⟩ a) ∧
      (∀ i ∈ callSites (readJob p s job), Span ⟨base, executableExtent⟩ (sitePC base i) 4)

def TerminationClaim : Prop :=
  ∀ p base job left right out target inputs s, Entry p base job left right out target inputs s →
    ∃ t, Serial p base job left right out target s t ∧ t.regs.get? .PC = some target ∧
      (callSites (readJob p s job)).length ≤ 24 + 9 * (readJob p s job).count.toNat

def ConcurrencyClaim : Prop :=
  ∀ p base job left right out target inputs s, Entry p base job left right out target inputs s →
    let j := readJob p s job
    ∀ groups : List (List Peer), groups.length = (callSites j).length + 1 →
      SafeBatch p base inputs ⟨out, 8⟩ groups.flatten →
      ∃ t, Serial p base job left right out target s t ∧
        Scheduled base target groups (callSites j) (callEvents base job left right out j) s
          (applyPeers t groups.flatten) ∧ ABI target s (applyPeers t groups.flatten) ∧
        Result p job left right out s t

def PublicTraceClaim : Prop :=
  ∀ p base job left right out target inputs s u, Entry p base job left right out target inputs s →
    Entry p base job left right out target inputs u → readJob p s job = readJob p u job →
    ∃ t v events, Observed base (callSites (readJob p s job)) events s t ∧
      Observed base (callSites (readJob p u job)) events u v

def DisclosureClaim : Prop :=
  ∀ p base job left right out target inputs s, Entry p base job left right out target inputs s →
    ∃ t, Serial p base job left right out target s t ∧ Kept s t ∧
      Result p job left right out s t ∧ ((outcome p s job left right).isSome = true → Cleared t)

def timingSafe (inst : instruction) : Bool :=
  match inst with
  | .LOAD .. | .STORE .. | .RTYPE .. | .ITYPE .. | .BTYPE .. | .JAL .. | .JALR .. => true
  | _ => false

def TimingClaim : Prop := sites.all (fun s => timingSafe s.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop :=
  ∀ p base job left right out target inputs s, Entry p base job left right out target inputs s →
    ∃ t, Serial p base job left right out target s t ∧ ABI target s t ∧ Frame p ⟨out, 8⟩ s t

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

end Libp2p.ByteEquality.RISCV64
