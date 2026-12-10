import Proofs.VarintGetX86_64Concurrency
import Proofs.Baseline

namespace Libp2p.VarintGet.X86_64

open X86
open Discv5.Baseline (Requirements)
open VarintPut.X86_64 (applyStateWrites StateEq)

def AcrossCalls (post : Val → Cpu → List UInt8 → Cpu → List Observation → Prop) : Prop :=
  ∀ base s input, CallInput base s input → ∃ final trace,
    FirstReturn base (returnAddress s) s trace final ∧ post base s input final trace

def OutputMatches (s final : Cpu) (input : List UInt8) : Prop :=
  final.regs.get .rax = 0 ∧ final.mem = resultMemory s input

def OutputFrame (s final : Cpu) : Prop :=
  ∀ a, ¬Output (s.regs.get .rdx) a → final.mem.read a = s.mem.read a

def PublicTrace (base : Val) (s : Cpu) (input : List UInt8) (trace : List Observation) : Prop :=
  trace.map Observation.pc = (callSites input).map (fun site => base + BitVec.ofNat 64 offsets[site.val]) ∧
    trace.map Observation.width = (callSites input).map (fun site => instructions[site.val].len) ∧
    accesses trace = callAccesses s input

def ReferenceClaim : Prop := AcrossCalls fun _ s input final _ => OutputMatches s final input

def ABIClaim : Prop := AcrossCalls fun _ s _ final _ =>
  final.rip = returnAddress s ∧ final.ms = none ∧
    final.regs.get .rsp = s.regs.get .rsp + 8 ∧ preservedState final = preservedState s

def MemoryClaim : Prop := AcrossCalls fun _ s input final trace =>
  accesses trace = callAccesses s input ∧ OutputFrame s final

def TerminationClaim : Prop := AcrossCalls fun _ _ _ _ trace => trace.length ≤ 151

def ConcurrencyClaim : Prop := AcrossCalls fun base s _ final trace =>
  ∀ slots : List (List PeerWrite), slots.length = trace.length →
    (∀ w ∈ slots.flatten, Disjoint base trace w) →
    ∃ ending, ScheduledReturn base (returnAddress s) s trace ending ∧
      StateEq (applyStateWrites final slots.flatten) ending

def PublicTraceClaim : Prop := AcrossCalls fun base s input _ trace => PublicTrace base s input trace

def DisclosureClaim : Prop := AcrossCalls fun base s input final trace =>
  OutputMatches s final input ∧ OutputFrame s final ∧ PublicTrace base s input trace ∧
    preservedState final = preservedState s

/-- Architectural timing model for register arithmetic, ordinary memory and direct control flow. -/
def timingSafe (inst : Instr) : Bool := match inst.op with
  | .mov .q (.reg _) (.mem _) => true
  | .mov .q (.mem _) (.reg _) => true
  | .mov .d (.reg _) (.reg _) => true
  | .mov .q (.reg _) (.imm _) => true
  | .movx .zero .d .b _ (.mem _) => true
  | .shift .shl .q (.reg _) .cl => true
  | .bin .xor .d (.reg _) (.reg _) => true
  | .bin .xor .q (.reg _) (.reg _) => true
  | .bin .cmp .d (.reg _) (.reg _) => true
  | .bin .cmp .q (.reg _) (.reg _) => true
  | .bin .add .d (.reg _) (.reg _) => true
  | .bin .add .q (.reg _) (.reg _) => true
  | .bin .and .d (.reg _) (.reg _) => true
  | .bin .and .q (.reg _) (.reg _) => true
  | .bin .test .d (.reg _) (.reg _) => true
  | .bin .test .q (.reg _) (.reg _) => true
  | .bin .cmp .d (.reg _) (.imm _) => true
  | .bin .cmp .q (.reg _) (.imm _) => true
  | .bin .add .d (.reg _) (.imm _) => true
  | .bin .add .q (.reg _) (.imm _) => true
  | .bin .and .d (.reg _) (.imm _) => true
  | .bin .and .q (.reg _) (.imm _) => true
  | .bin .test .d (.reg _) (.imm _) => true
  | .bin .test .q (.reg _) (.imm _) => true
  | .un .inc .q (.reg _) => true
  | .jcc .ae _ => true
  | .jmp (.rel _) => true
  | .ret => true
  | .jcc .e _ => true
  | .jcc .ne _ => true
  | _ => false

def TimingClaim : Prop := instructions.all timingSafe = true ∧ TerminationClaim

/-- Integer and memory instructions, local branches and return have no modeled
external actions. The core state and segment bases in `preservedState` are kept. -/
def EffectsClaim : Prop := instructions.all timingSafe = true ∧
  AcrossCalls fun _ s _ final _ => preservedState final = preservedState s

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

end Libp2p.VarintGet.X86_64
