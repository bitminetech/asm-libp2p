import Requirements.GsProposalRISCV64
import Proofs.Baseline

noncomputable section
namespace Libp2p.GsProposal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (applyPeerWrites)

def AcrossEntries (claim : Placement → Call → Machine → Prop) : Prop :=
  ∀ p c s, Entry p c s → claim p c s

def Run (p : Placement) (c : Call) (s t : Machine) : Prop :=
  Retires c s (publicTrace c (selected p s c)) t

def OutputMatches (p : Placement) (c : Call) (s t : Machine) : Prop :=
  let words := proposal (selected p s c)
  ∀ i < 8,
    (p.view t).byteAt (c.output + BitVec.ofNat 64 i) = (words.1 >>> (8 * i)).setWidth 8 ∧
    (p.view t).byteAt (c.output + 8 + BitVec.ofNat 64 i) = (words.2 >>> (8 * i)).setWidth 8

def ReferenceClaim : Prop := AcrossEntries fun p c s =>
  ∃ t, Run p c s t ∧ t.regs.get? .x10 = some 0#64 ∧
    t.mem = referenceMemory p s c ∧ OutputMatches p c s t

def ABIClaim : Prop := AcrossEntries fun p c s =>
  ∃ t, Run p c s t ∧ t.regs.get? .PC = some c.stop ∧
    ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r

def Allowed (c : Call) (writing : Bool) (a : Address) : Prop :=
  if writing then (⟨c.output, outputBytes⟩ : Region).Contains a else readSpan c a

def MemoryClaim : Prop := AcrossEntries fun p c s =>
  ∃ t, Run p c s t ∧ RAMFrame p.ordinary s t ∧
    (∀ a, (∀ j : Fin outputBytes, a ≠ p.physical c.output + BitVec.ofNat 64 j.val) →
      t.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    ∀ event ∈ publicTrace c (selected p s c), ∀ w a n, event.data = some (w, a, n) →
      ∀ i < n, Allowed c w (a + BitVec.ofNat 64 i)

def TerminationClaim : Prop := AcrossEntries fun p c s =>
  ∃ t, Run p c s t ∧ t.regs.get? .PC = some c.stop ∧
    (publicTrace c (selected p s c)).length = 18 ∧
    ∀ other events, Retires c s events other → other = t ∧ events = publicTrace c (selected p s c)

def ConcurrencyClaim : Prop := AcrossEntries fun p c s =>
  ∀ slots : List (List (Address × BitVec 8)), slots.length = 19 →
    (∀ w ∈ slots.flatten, PeerSafe p c w.1) →
    ∃ serial, Run p c s serial ∧ serial.mem = referenceMemory p s c ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves p c s (publicTrace c (selected p s c)) final ∧
      final.regs.get? .PC = some c.stop ∧ final.regs.get? .x10 = some 0#64 ∧
      OutputMatches p c s final

def PublicTraceClaim : Prop := ∀ p q c s t,
  Entry p c s → Entry q c t →
  v12 p s c = v12 q t c → v13 p s c = v13 q t c → index p s c = index q t c →
  ∃ a b, Run p c s a ∧ Run q c t b ∧
    publicTrace c (selected p s c) = publicTrace c (selected q t c)

def DisclosureClaim : Prop := AcrossEntries fun p c s =>
  ∃ t, Run p c s t ∧ t.regs.get? .x10 = some 0#64 ∧
    t.mem = referenceMemory p s c ∧ Kept s t

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _
  | .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .SLTU) | .RTYPE (_, _, _, .SUB)
  | .RTYPE (_, _, _, .AND) | .UTYPE (_, _, .AUIPC) | .ITYPE (_, _, _, .ADDI)
  | .SHIFTIOP (4, _, _, .SLLI) | .JALR _ => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.scalar) = true ∧
  AcrossEntries fun p c s => ∃ t, Run p c s t ∧ (publicTrace c (selected p s c)).length = 18

def EffectsClaim : Prop := AcrossEntries fun p c s =>
  ∃ t, Run p c s t ∧ t.tags = s.tags ∧ t.sailOutput = s.sailOutput ∧
    t.cycleCount = s.cycleCount ∧ t.choiceState = s.choiceState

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

end Libp2p.GsProposal.RISCV64
