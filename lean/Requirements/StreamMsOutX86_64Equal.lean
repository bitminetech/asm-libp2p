import Requirements.PBBytesX86_64Equal
import Requirements.GSAllocX86_64Equal
import Models.StreamMsOutX86_64Schedule

namespace Libp2p.StreamMsOut.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (i : Instr) : Bool := StreamQueue.X86_64.timingSafe i || MsPut.X86_64.timingSafe i

def PublicTraceClaim : Prop := ∀ rights b s t q bytes,
  Boundary rights b s q →
  let w := {q with bytes := bytes}
  q.bytes.length = bytes.length → src s = src t → Boundary rights b t w →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ x y z u sf x' y' z' u' tf, Path rights b s x y z u sf q ∧
    Path rights b t x' y' z' u' tf w ∧ events b s x z q = events b t x' z' w

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = status q ∧ t.mem = result b s q ∧
    Correct q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (∀ x y z w, Path r b s x y z w t q → steps b s x z q ≤ 2700 + 6*q.bytes.length + 6*q.frame.length) ∧
    ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = status q ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    MsPut.X86_64.requirements.timing ∧ StreamQueue.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamMsOut.X86_64
