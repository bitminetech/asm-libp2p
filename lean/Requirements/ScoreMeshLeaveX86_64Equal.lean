import Requirements.BehaviourPenaltyX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Models.ScoreMeshLeaveX86_64Contract

namespace Libp2p.ScoreMeshLeave.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .vmovsld .q _ _ | .vmovsst .q _ _ | .varith .add .q _ _ | .varith .sub .q _ _
  | .varith .mul .q _ _ | .vcomis false .q _ _ | .jcc .be _ | .jcc .e _
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .test .q _ _
  | .bin .cmp .q _ _ | .bin .xor .d _ _ | .ret => true
  | _ => false

def Execution (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  Segment r b s (events b s q) t

def FlagsResult (s t : Cpu) (q : Request) :=
  t.mxcsr = finalFlags s.mxcsr q

def PublicTraceClaim : Prop := ∀ r b s t q,
  Boundary r b s q → Boundary r b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rcx = t.regs.rcx → s.regs.rsp = t.regs.rsp →
  ∃ left right, Execution r b s left q ∧ Execution r b t right q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Execution r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ t.mem = result s q ∧ FlagsResult s t q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 27 ∧
    ∀ u, Execution r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _r _b s t q => ABI s t ∧ FlagsResult s t q ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreMeshLeave.X86_64
