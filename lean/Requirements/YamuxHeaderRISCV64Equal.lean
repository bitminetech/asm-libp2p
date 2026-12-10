import Models.YamuxHeaderRISCV64Trace
import Reference.YamuxHeader

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- The loader establishes the instruction image. The Linux boundary supplies
    stable user-mode grants for ordinary RAM. The caller supplies individually
    valid input loans, an exclusive output and the normal link/stack boundary. -/
structure Entry (p : Placement) (s : Machine) (base target : Address) (args : Arguments) : Prop where
  boundary : Boundary p s base args.inputs args.output
  codeValid : (⟨base, executableExtent⟩ : Region).Valid
  loaded : ImageMapped (p.view s) base
  codeAligned : base.toNat % 2 = 0
  pc : s.regs.get? .PC = some (sitePC base 0)
  kindReg : s.regs.get? .x10 = some args.kind
  flagsReg : s.regs.get? .x11 = some args.flags
  idReg : s.regs.get? .x12 = some args.streamId
  lengthReg : s.regs.get? .x13 = some args.length
  outputReg : s.regs.get? .x14 = some args.header
  linkReg : s.regs.get? .x1 = some target
  inputValid : ∀ r ∈ args.inputs, r.Valid
  outputValid : args.output.Valid
  kindAligned : args.kind.toNat % 8 = 0
  flagsAligned : args.flags.toNat % 8 = 0
  idAligned : args.streamId.toNat % 8 = 0
  lengthAligned : args.length.toNat % 8 = 0
  outputAligned : args.header.toNat % 8 = 0
  inputOutputSeparate : ∀ address ∈ args.inputAddresses, ∀ (i : Fin 8) (j : Fin 12),
    p.physical (address + BitVec.ofNat 64 i.val) ≠ p.physical (args.header + BitVec.ofNat 64 j.val)
  stackAligned : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access target 0 = 0#1
  returnExecutable : p.executable target
  returnOutside : ReturnOutside base target

def referenceBytes (p : Placement) (s : Machine) (args : Arguments) : List (BitVec 8) :=
  (fromWords (UInt64.ofBitVec (mappedBytes (p.view s) args.kind 8))
    (UInt64.ofBitVec (mappedBytes (p.view s) args.flags 8))
    (UInt64.ofBitVec (mappedBytes (p.view s) args.streamId 8))
    (UInt64.ofBitVec (mappedBytes (p.view s) args.length 8))).map UInt8.toBitVec

def OutputBytes (p : Placement) (s u : Machine) (args : Arguments) : Prop :=
  ∀ i, i < 12 → (p.view u).byteAt (args.header + BitVec.ofNat 64 i) = (referenceBytes p s args)[i]!

def Run (base target : Address) (s u : Machine) (args : Arguments) : Prop :=
  ObservedReplay base s sites (callTrace base args) u ∧ ReturnOutside base target ∧ u.regs.get? .PC = some target

def ReferenceClaim : Prop := ∀ p s base target args, Entry p s base target args → ∃ u, Run base target s u args ∧
  (referenceBytes p s args).length = 12 ∧ u.regs.get? .x10 = some 0#64 ∧ OutputBytes p s u args

def ABIClaim : Prop := ∀ p s base target args, Entry p s base target args → ∃ u, Run base target s u args ∧
  u.regs.get? .x10 = some 0#64 ∧ Kept s u

def MemoryClaim : Prop := ∀ p s base target args, Entry p s base target args → ∃ u, Run base target s u args ∧
  Frame p args.output s u ∧
  (∀ event ∈ callTrace base args, ∀ address width, event.data = some (.read address width) →
    ∃ r ∈ args.inputs, Span r address width) ∧
  (∀ event ∈ callTrace base args, ∀ address width, event.data = some (.write address width) →
    Span args.output address width)

def TerminationClaim : Prop := ∀ p s base target args, Entry p s base target args → ∃ u, Run base target s u args ∧
  sites.length = 25 ∧ ∀ v, Replay base s sites v → v = u

def ConcurrencyClaim : Prop := ∀ p s base target args, Entry p s base target args →
  ∀ slots : List (List (Address × BitVec 8)), slots.length = 26 →
    (∀ w ∈ slots.flatten, PeerSafe p base args.inputs args.output w.1) →
    ∃ u, FirstReturnInterleaves base target (PeerSafe p base args.inputs args.output) s sites u ∧
      u.regs.get? .x10 = some 0#64 ∧ Kept s u ∧ OutputBytes p s u args

/-- The code placement, five pointer values and link are public. Input
    words may be secret. Call timing and use of output belong to the caller. -/
def PublicTraceClaim : Prop := ∀ p q s t base target args, Entry p s base target args →
  Entry q t base target args →
  ∃ u v, Run base target s u args ∧ Run base target t v args ∧
    ∃ trace, ObservedReplay base s sites trace u ∧ ObservedReplay base t sites trace v

def DisclosureClaim : Prop := ∀ p s base target args, Entry p s base target args → ∃ u, Run base target s u args ∧
  Frame p args.output s u ∧ u.regs.get? .x10 = some 0#64 ∧ OutputBytes p s u args

def TimingClaim : Prop :=
  image.length = 96 ∧ sites.all (fun site => timingAllowed site.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ p s base target args, Entry p s base target args → ∃ u, Run base target s u args ∧
  u.tags = s.tags ∧ u.sailOutput = s.sailOutput ∧ u.cycleCount = s.cycleCount ∧ u.choiceState = s.choiceState

def requirements : Discv5.Baseline.Requirements where
  image := image.map (fun byte => UInt8.ofBitVec byte)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.YamuxHeader.RISCV64
