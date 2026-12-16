import Requirements.PBBytesX86_64Equal
import Requirements.GSAllocX86_64Equal
import Models.StreamQueueX86_64Schedule

namespace Libp2p.StreamQueue.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .call (.rel _) => true
  | _ => PBBytes.X86_64.timingSafe i || GSAlloc.X86_64.timingSafe i

def PublicTraceClaim : Prop := ∀ rights b s t q bytes,
  Boundary rights b s q →
  let w := {q with bytes := bytes}
  q.count = bytes.length → src s = src t → Boundary rights b t w →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf w ∧ events b s q = events b t w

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
  Results (fun r b s t q => (events b s q).length ≤ 2640 + 6*q.count ∧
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
    GSAlloc.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamQueue.X86_64
