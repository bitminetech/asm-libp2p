import Proofs.NoiseNonceRISCV64Call

namespace Libp2p.NoiseNonce.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (Machine Frame volatile Observation applyPeerWrites)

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
  outputHighAligned : (out + 8).toNat % 8 = 0
  outputExtent : out.toNat + 16 ≤ 2^64
  linkAligned : Sail.BitVec.access target 0 = 0#1
  inputLoan : ∃ r ∈ inputs, Span r input 8
  outputLoan : Span output out 8
  outputHighLoan : Span output (out + 8) 8
  stackAligned : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  inputOutputSeparate : ∀ i < 8, ∀ j < 16,
    p.physical (input + BitVec.ofNat 64 i) ≠ p.physical (out + BitVec.ofNat 64 j)
  returnOutside : ∀ site ∈ sites, base + BitVec.ofNat 64 site.offset ≠ target

def outputVector (p : Placement) (u : Machine) (out : Address) : Vector UInt8 16 :=
  Vector.ofFn fun i => UInt8.ofBitVec ((p.view u).byteAt (out + BitVec.ofNat 64 i.val))
def outputBytes (p : Placement) (s u : Machine) (input out : Address) : Prop :=
  outputVector p u out = (reference (UInt64.ofBitVec (mappedBytes (p.view s) input 8))).1

def Run (_p : Placement) (s u : Machine) (base input out target : Address) : Prop :=
  FirstReturn base target s (trace base input out) u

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
  (trace base input out).length = 7 ∧ u.regs.get? .PC = some target

def ConcurrencyClaim : Prop := ∀ p s base input out target inputs output,
  Entry p s base input out target inputs output → ∀ (slots : List (List (Address × BitVec 8))),
  slots.length = (trace base input out).length + 1 →
  (∀ w ∈ slots.flatten, PeerSafe p base input out w.1) →
  ∃ u, Interleaves base (PeerSafe p base input out) s (trace base input out) u ∧
  u.regs.get? .x10 = some 0#64 ∧ u.regs.get? .PC = some target ∧ outputBytes p s u input out

def PublicTraceClaim : Prop := ∀ p q s t base input out target otherTarget inputs output otherInputs otherOutput secondInput secondOut,
  Entry p s base input out target inputs output → Entry q t base secondInput secondOut otherTarget otherInputs otherOutput →
  input = secondInput → out = secondOut → trace base input out = trace base secondInput secondOut

def DisclosureClaim : Prop := MemoryClaim

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE _ | .BTYPE _ | .SHIFTIOP _ | .JAL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.length = 7 ∧ image.length = 24 ∧ sites.all (fun site => timingSafe site.scalar) = true ∧ TerminationClaim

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

end Libp2p.NoiseNonce.RISCV64
