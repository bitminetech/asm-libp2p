import Requirements.HeapFreeX86_64Equal
import Models.StreamAbortX86_64Contract

namespace Libp2p.StreamAbort.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _)
  | .bin .cmp .q _ _ | .bin .or .q _ _ | .bin .and .q _ _ | .bin .xor .d _ _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | .jcc .ne _ | .jcc .b _ | .bin .test .q _ _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp → s.regs.rdx = t.regs.rdx →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r b s t q => Footprint s t q ∧
    Discv5.Baseline.Equal StreamReset.X86_64.requirements ∧
    ∀ h ∈ q.reset.nodes, ∀ u, u.regs.rdi = s.regs.rdi → u.regs.rsi = StreamReset.X86_64.slot (nested b s q) →
      u.regs.rsp = StreamReset.X86_64.frame (nested b s q) →
      HeapFree.X86_64.Safe u h (StreamReset.X86_64.middle (b+160) (nested b s q) h))
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 65 + 942*q.reset.nodes.length ∧ ∀ u, Run r b s u q → u = t)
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
  timing := instructions.all timingSafe = true ∧ StreamReset.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.StreamAbort.X86_64
