import Proofs.VarintGetRISCV64Peers
import Proofs.Baseline

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintPut.RISCV64 (applyPeerWrites)

def AcrossCalls (post : Placement → Address → Address → Address → Address → Address →
    Machine → List UInt8 → Machine → List Observation → Prop) : Prop :=
  ∀ p base source extent output stop s input,
    CallInput p s base source extent output stop input → KnownGPR s →
    ∃ final trace, Run base stop s trace final ∧ final.regs.get? .PC = some stop ∧
      post p base source extent output stop s input final trace

def OutputMatches (p : Placement) (s final : Machine) (output : Address) (input : List UInt8) : Prop :=
  final.regs.get? .x10 = some 0 ∧ final.mem = resultMemory p s output input

def OutputFrame (p : Placement) (s final : Machine) (output : Address) : Prop :=
  ∀ a, ¬OutputRegion p output a → final.mem[a.toNat]? = s.mem[a.toNat]?

def PublicTrace (base source extent output : Address) (input : List UInt8) (trace : List Observation) :
    Prop :=
  fetches trace = fetchTrace base (callSites input) ∧ accesses trace = callAccesses source extent output input

def ReferenceClaim : Prop := AcrossCalls fun p _ _ _ output _ s input final _ =>
  OutputMatches p s final output input

def ABIClaim : Prop := AcrossCalls fun _ _ _ _ _ _ s _ final _ => Kept s final

def MemoryClaim : Prop := AcrossCalls fun p _ source extent output _ s input final trace =>
  accesses trace = callAccesses source extent output input ∧ OutputFrame p s final output

def TerminationClaim : Prop := AcrossCalls fun _ _ _ _ _ _ _ _ _ trace => trace.length ≤ 132

def ConcurrencyClaim : Prop := AcrossCalls fun p base source extent output stop s input final trace =>
  ∀ slots : List (List PeerWrite), slots.length = trace.length →
    SafeBatch p base source extent output (staged input).length slots.flatten →
    ScheduledReturn base stop s slots trace (applyPeerWrites final slots.flatten)

def PublicTraceClaim : Prop := AcrossCalls fun _ base source extent output _ _ input _ trace =>
  PublicTrace base source extent output input trace

def DisclosureClaim : Prop := AcrossCalls fun p base source extent output _ s input final trace =>
  OutputMatches p s final output input ∧ OutputFrame p s final output ∧
    PublicTrace base source extent output input trace ∧ Kept s final

/-- Architectural timing model for Sail's ordinary RAM and supported integer forms. -/
def timingSafe : instruction → Bool
  | .LOAD (_, _, _, _, 1) => true
  | .LOAD (_, _, _, _, 8) => true
  | .C_LD _ => true
  | .C_SD _ => true
  | .C_LI _ => true
  | .C_ADDI _ => true
  | .C_ADD _ => true
  | .RTYPE (_, _, _, .ADD) => true
  | .RTYPE (_, _, _, .SLL) => true
  | .ITYPE (_, _, _, .ADDI) => true
  | .ITYPE (_, _, _, .ANDI) => true
  | .BTYPE (_, _, _, .BGEU) => true
  | .C_J _ => true
  | .C_JR (.Regidx 1) => true
  | .BTYPE (_, _, _, .BEQ) => true
  | .BTYPE (_, _, _, .BNE) => true
  | _ => false

def TimingClaim : Prop := sites.all (fun site => timingSafe site.instr) = true ∧ TerminationClaim

def EffectsClaim : Prop := AcrossCalls fun _ _ _ _ _ _ s _ final _ => Kept s final

def requirements : Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.VarintGet.RISCV64
