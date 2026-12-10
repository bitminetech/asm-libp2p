import Proofs.VarintLengthRISCV64Concurrency

namespace Libp2p.VarintLength.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Linux user-mode boundary, with ordinary, stable address translation and disjoint caller buffers. -/
structure Entry (p : Placement) (s : Machine) (base input out target : Address)
    (inputs : List Region) (output : Region) : Prop where
  boundary : Boundary p s base inputs output
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  loaded : ImageMapped (p.view s) base
  codeAligned : base.toNat % 2 = 0
  pc : s.regs.get? .PC = some (sitePC base 0)
  inputReg : s.regs.get? .x10 = some input
  outputReg : s.regs.get? .x11 = some out
  linkReg : s.regs.get? .x1 = some target
  inputAligned : input.toNat % 8 = 0
  outputAligned : out.toNat % 8 = 0
  inputExtent : input.toNat + 8 ≤ 2^64
  outputExtent : out.toNat + 8 ≤ 2^64
  linkAligned : Sail.BitVec.access target 0 = 0#1
  inputLoan : ∃ r ∈ inputs, Span r input 8
  outputLoan : Span output out 8
  stackAligned : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  inputOutputSeparate : ∀ i < 8, ∀ j < 8,
    p.physical (input + BitVec.ofNat 64 i) ≠ p.physical (out + BitVec.ofNat 64 j)
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target

def value (p : Placement) (s : Machine) (input : Address) : Nat :=
  reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))
def trace (p : Placement) (s : Machine) (base input out : Address) : List Observation :=
  callTrace base input out (mappedBytes (p.view s) input 8)
def outputBytes (p : Placement) (s u : Machine) (input out : Address) : Prop :=
  ∀ i < 8, (p.view u).byteAt (out + BitVec.ofNat 64 i) =
    ((BitVec.ofNat 64 (value p s input)) >>> (8 * i)).setWidth 8

def Run (p : Placement) (s u : Machine) (base input out target : Address) : Prop :=
  FirstReturn base target s (trace p s base input out) u

def ReferenceClaim : Prop := ∀ p s base input out target inputs output,
  Entry p s base input out target inputs output → ∃ u, Run p s u base input out target ∧ outputBytes p s u input out

def ABIClaim : Prop := ∀ p s base input out target inputs output,
  Entry p s base input out target inputs output → ∃ u, Run p s u base input out target ∧
  u.regs.get? .PC = some target ∧ u.regs.get? .x10 = some 0#64 ∧
  ∀ r, volatile r = false → u.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := ∀ p s base input out target inputs output,
  Entry p s base input out target inputs output → ∃ u, Run p s u base input out target ∧
  Frame p output s u ∧ outputBytes p s u input out

def TerminationClaim : Prop := ∀ p s base input out target inputs output,
  Entry p s base input out target inputs output → ∃ u, Run p s u base input out target ∧
  (trace p s base input out).length ≤ 43 ∧ u.regs.get? .PC = some target

def ConcurrencyClaim : Prop := ∀ p s base input out target inputs output,
  Entry p s base input out target inputs output → ∀ (slots : List (List (Address × BitVec 8))),
  slots.length = (trace p s base input out).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base input out w.1) →
  ∃ u, Interleaves base (PeerSafe p base input out) s (trace p s base input out) u ∧
  u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧ outputBytes p s u input out

def PublicTraceClaim : Prop := ∀ p q s t base input out target otherTarget inputs output otherInputs otherOutput,
  Entry p s base input out target inputs output → Entry q t base input out otherTarget otherInputs otherOutput →
  mappedBytes (p.view s) input 8 = mappedBytes (q.view t) input 8 →
  trace p s base input out = trace q t base input out

def DisclosureClaim : Prop := MemoryClaim

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE _ | .BTYPE _ | .SHIFTIOP _ | .JAL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.length = 10 ∧ image.length = 30 ∧ sites.all (fun site => timingSafe site.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ p s base input out target inputs output,
  Entry p s base input out target inputs output → ∃ u, Run p s u base input out target ∧
  u.tags = s.tags ∧ u.sailOutput = s.sailOutput ∧ u.cycleCount = s.cycleCount ∧ u.choiceState = s.choiceState

def requirements : Discv5.Baseline.Requirements where
  image := image.map (fun b => UInt8.ofNat b.toNat)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.VarintLength.RISCV64
