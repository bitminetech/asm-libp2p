import Proofs.VarintGetARM64Execution
import Proofs.Baseline

namespace Libp2p.VarintGet.ARM64

open Arm64
open Discv5.Baseline (Requirements arm64Image)
open VarintPut.ARM64 (ambient)

def AcrossCalls (post : Word → State → List UInt8 → State → List Event → Prop) : Prop :=
  ∀ base s input, CallInput base s input → ∃ final trace,
    Run (program base) s trace final ∧ final.pc = s.readReg64 .lr ∧
    (∀ event ∈ trace, event.1 ≠ s.readReg64 .lr) ∧ post base s input final trace

def OutputMatches (s final : State) (input : List UInt8) : Prop :=
  final.readReg64 .x0 = 0 ∧
    final.mem = (s.mem.write64 (s.readReg64 .x2) (expectedWords input).1).write64
      (s.readReg64 .x2 + 8) (expectedWords input).2

def OutputFrame (s final : State) : Prop :=
  ∀ address, (∀ index < 16, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 index) →
    final.mem.cells address = s.mem.cells address

def PublicTrace (base : Word) (s : State) (input : List UInt8) (trace : List Event) : Prop :=
  trace.map Prod.fst = (callSites input).map (fun offset => base + BitVec.ofNat 64 offset) ∧
    accesses trace = callAccesses s input

def ReferenceClaim : Prop := AcrossCalls fun _ s input final _ => OutputMatches s final input

def ABIClaim : Prop := AcrossCalls fun _ s _ final _ =>
  final.status = s.status ∧ final.sp = s.sp ∧
    ∀ reg, PreservedReg reg → final.readReg64 reg = s.readReg64 reg

def MemoryClaim : Prop := AcrossCalls fun _ s input final trace =>
  accesses trace = callAccesses s input ∧ OutputFrame s final

def TerminationClaim : Prop := AcrossCalls fun _ _ _ _ trace => trace.length ≤ 122

def ConcurrencyClaim : Prop := AcrossCalls fun base s _ final trace =>
  ∀ slots : List (List PeerWrite), slots.length = trace.length →
    (∀ write ∈ slots.flatten, ∀ event ∈ trace, Avoids write.1 event) →
    ScheduledReturn (program base) (s.readReg64 .lr) s trace (patches final slots.flatten)

def PublicTraceClaim : Prop := AcrossCalls fun base s input _ trace => PublicTrace base s input trace

def DisclosureClaim : Prop := AcrossCalls fun base s input final trace =>
  OutputMatches s final input ∧ OutputFrame s final ∧ PublicTrace base s input trace ∧
    ambient final = ambient s

/-- Architectural timing model for the integer and ordinary memory forms used by this leaf. -/
def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) => true
  | .ldr .W32 .B8 false _ (.RegOffset _ _ .UXTX 0) => true
  | .stp .W64 _ _ (.Offset _ 0) => true
  | .moveWide .W64 .MOVZ _ _ _ => true
  | .moveWide .W64 .MOVN _ _ _ => true
  | .addSubImm _ .ADD _ _ _ false => true
  | .addSubShift .W64 .ADD _ _ _ .LSL 0 => true
  | .addSubImm _ .SUBS _ _ _ false => true
  | .addSubShift .W64 .SUBS _ _ _ .LSL 0 => true
  | .logicalImm _ .AND _ _ _ => true
  | .dataProc2 .W64 .LSLV _ _ _ => true
  | .bCond .CS _ => true
  | .tbz .W32 _ _ 7 _ => true
  | .cbz .W32 _ _ _ => true
  | .b _ => true
  | .ret .lr => true
  | .bCond .EQ _ => true
  | .bCond .NE _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

def EffectsClaim : Prop := AcrossCalls fun _ s _ final _ => ambient final = ambient s

def requirements : Requirements where
  image := arm64Image image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.VarintGet.ARM64
