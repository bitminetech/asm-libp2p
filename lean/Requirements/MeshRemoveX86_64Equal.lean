import Requirements.BehaviourPenaltyX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Models.MeshRemoveX86_64Contract

namespace Libp2p.MeshRemove.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .bin .sub .q _ _ | .bin .add .q _ _ | .bin .and .q _ _
  | .call (.rel _) | .ret => true
  | _ => false

def Execution (r : Rights) (b : Word) (s u : Cpu) (q : Request) :=
  ∃ t v, Segment r b s (before b s) t ∧
    ScoreMeshLeave.X86_64.Segment r (b+13056) t (inner b s q) v ∧
    Segment r b v (after b s) u

def FlagsResult (s t : Cpu) (q : Request) :=
  t.mxcsr = ScoreMeshLeave.X86_64.finalFlags s.mxcsr q.departure

def PublicTraceClaim : Prop := ∀ r b s t q,
  Boundary r b s q → Boundary r b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rcx = t.regs.rcx → s.regs.rsp = t.regs.rsp →
  ∃ left right, Execution r b s left q ∧ Execution r b t right q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Execution r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q ∧ FlagsResult s t q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t _q => Footprint s t)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 41 ∧
    ∀ u, Execution r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => ABI s t ∧ FlagsResult s t q ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ ScoreMeshLeave.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MeshRemove.X86_64
