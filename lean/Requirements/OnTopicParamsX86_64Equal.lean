import Requirements.HeapFreeX86_64Equal
import Models.OnTopicParamsX86_64Contract

namespace Libp2p.OnTopicParams.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .imulr .q _ _ _ | .bin .test .q _ _ | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .add .q _ _ | .bin .xor .d _ _
  | .movx .zero .d .b _ _ | .un .inc .q _ | .un .dec .q _ | .lea .q _ _ | .bin .sub .q _ _
  | .ret | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | .bin .or .q _ _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ searchEvents b s q = searchEvents b t q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = status q ∧ t.mem = result s q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (searchEvents b s q).length + (events b s q).length ≤
    (8 * q.count + 21) * q.entries.length + 400 ∧
    ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = status q ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _r _b s t q => Preserved s t ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := TopicGet.Scan.X86_64.image ++ image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := (TopicGet.Scan.X86_64.instructions ++ instructions).all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnTopicParams.X86_64
