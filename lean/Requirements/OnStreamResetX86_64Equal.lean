import Requirements.HeapFreeX86_64Equal
import Models.OnStreamResetX86_64Run
import Requirements.StreamResetX86_64Equal
import Requirements.OnStreamCloseX86_64Equal

namespace Libp2p.OnStreamReset.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (i : Instr) := OnStreamClose.X86_64.timingSafe i || StreamReset.X86_64.timingSafe i

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def ChildSafe (b : Val) (s : Cpu) (xs : List StreamReset.Node) :=
  ∀ h ∈ xs, ∀ u : Cpu, u.regs.rdi = s.regs.rdi → u.regs.rsi = StreamReset.X86_64.slot s → u.regs.rsp = StreamReset.X86_64.frame s → HeapFree.X86_64.Safe u h (StreamReset.X86_64.middle b s h)

def MemoryClaim : Prop :=
  Results (fun _r b s t q => Footprint s t q ∧
    (found q → ChildSafe (b+400) (seed b s q) q.reset.nodes))
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 41 + 942*q.reset.nodes.length ∧
    (found q → ∀ h ∈ q.reset.nodes, (HeapFree.reference h).length ≤ 108) ∧ ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ t.mem = result b s q)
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
  timing := instructions.all timingSafe = true ∧ StreamReset.X86_64.instructions.all StreamReset.X86_64.timingSafe = true ∧ HeapFree.X86_64.instructions.all HeapFree.X86_64.timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnStreamReset.X86_64
