import Models.PBSizeRISCV64Call
import Proofs.Baseline

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure Entry (p : Placement) (s : Machine) (base field length output stop : Address) : Prop where
  boundary : Boundary p s base field length output stop
  image : ImageMapped (p.view s) base
  returnExecutable : p.executable stop
  pc : s.regs.get? .PC = some (sitePC base 0)
  fieldPtr : s.regs.get? .x10 = some field
  lengthPtr : s.regs.get? .x11 = some length
  outputPtr : s.regs.get? .x12 = some output
  returnPtr : s.regs.get? .x1 = some stop

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address → Address → Address → Prop) :=
  ∀ p s base field length output stop, Entry p s base field length output stop →
    claim p s base field length output stop

def inputWord (p : Placement) (s : Machine) (ptr : Address) : UInt64 :=
  UInt64.ofBitVec (mappedBytes (p.view s) ptr 8)

def path (p : Placement) (s : Machine) (field length : Address) : List (Fin 22) :=
  invocationPath (inputWord p s field) (inputWord p s length)

def trace (p : Placement) (s : Machine) (field length output : Address) : List (Fin 22 × Option Address) :=
  publicTrace field length output (path p s field length)

def Serial (p : Placement) (base field length output : Address) (s t : Machine) : Prop :=
  Observed base (trace p s field length output) s t

def WireLength (field length : UInt64) : Nat :=
  (EthLib.Networking.Encoding.Protobuf.encodeKey field.toNat 2).length +
    (EthLib.Networking.Encoding.Varint.encode length).length + length.toNat

def Output (p : Placement) (output : Address) (s t : Machine) (n : Nat) : Prop :=
  if n < 2^64 then t.regs.get? .x10 = some 0#64 ∧
    ∀ i < 8, (p.view t).byteAt (output + BitVec.ofNat 64 i) = ((BitVec.ofNat 64 n >>> (8 * i)).setWidth 8)
  else t.regs.get? .x10 = some 5#64 ∧
    ∀ i < 8, (p.view t).byteAt (output + BitVec.ofNat 64 i) = (p.view s).byteAt (output + BitVec.ofNat 64 i)

def ABI (s t : Machine) (stop : Address) : Prop :=
  t.regs.get? .PC = some stop ∧
  ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r

def Outside (p : Placement) (output physical : Address) : Prop :=
  ∀ i < 8, physical ≠ p.physical output + BitVec.ofNat 64 i

def ReferenceClaim : Prop := AcrossEntries fun p s base f l o _ =>
  ∃ t, Serial p base f l o s t ∧ Output p o s t (WireLength (inputWord p s f) (inputWord p s l))

def ABIClaim : Prop := AcrossEntries fun p s base f l o stop =>
  ∃ t, Serial p base f l o s t ∧ ABI s t stop

def MemoryClaim : Prop := AcrossEntries fun p s base f l o _ =>
  ∃ t, Serial p base f l o s t ∧ RAMFrame p.ordinary s t ∧
    ∀ a, Outside p o a → t.mem[a.toNat]? = s.mem[a.toNat]?

def TerminationClaim : Prop := AcrossEntries fun p s base f l o stop =>
  ∃ t, Serial p base f l o s t ∧ FirstReturn base stop (path p s f l) s t ∧ (path p s f l).length ≤ 86

def ConcurrencyClaim : Prop := AcrossEntries fun p s base f l o stop =>
  ∀ slots : List Writes, slots.length = (path p s f l).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe p base f l o w.1) →
    ∃ serial, Serial p base f l o s serial ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves base (trace p s f l o) slots s final ∧ ABI s final stop ∧
        Output p o s final (WireLength (inputWord p s f) (inputWord p s l))

def PublicTraceClaim : Prop := ∀ p q s t base f l o stop,
  Entry p s base f l o stop → Entry q t base f l o stop →
  inputWord p s f = inputWord q t f → inputWord p s l = inputWord q t l →
  ∃ a b, Serial p base f l o s a ∧ Serial q base f l o t b ∧ trace p s f l o = trace q t f l o

def DisclosureClaim : Prop := AcrossEntries fun p s base f l o _ =>
  ∃ t, Serial p base f l o s t ∧ Output p o s t (WireLength (inputWord p s f) (inputWord p s l)) ∧
    Kept s t ∧ ∀ a, Outside p o a → t.mem[a.toNat]? = s.mem[a.toNat]?

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .RTYPE (_, _, _, .ADD) => true
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ORI) | .SHIFTIOP (_, _, _, .SLLI)
  | .SHIFTIOP (_, _, _, .SRLI) | .BTYPE _ | .JAL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop := AcrossEntries fun p s base f l o _ =>
  ∃ t, Serial p base f l o s t ∧ t.tags = s.tags ∧ t.sailOutput = s.sailOutput ∧
    t.cycleCount = s.cycleCount ∧ t.choiceState = s.choiceState

def requirements : Discv5.Baseline.Requirements where
  image := image.map fun b => UInt8.ofBitVec b
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.PBSize.RISCV64
