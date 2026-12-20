import Requirements.PeerScoreX86_64Access

namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)

structure Entry (rights : Rights) (c : Call) (s : Cpu) : Prop where
  env : Boundary rights c s
  linked : Linked rights c s

def Execution (rights : Rights) (c : Call) (s : Cpu) (es : List Event) (t : Cpu) :=
  Path rights c s es t ∧ t.rip = c.caller

def Results (post : Call → Cpu → List Event → Cpu → Prop) :=
  ∀ rights c s, Entry rights c s → ∀ es t, Execution rights c s es t → post c s es t

def Value (c : Call) (t : Cpu) :=
  t.regs.rax = (reference .x86_64 c.a.q).1 ∧
  peek t.mem c.a.output = (reference .x86_64 c.a.q).2

def ReferenceClaim := Results (fun c _ _ u => Value c u)
def ABIClaim := Results (fun c s _ u => Restored c s u)
def MemoryClaim : Prop :=
  Discv5.Baseline.Equal PeerIdx.X86_64.requirements ∧
  Discv5.Baseline.Equal Params.X86_64.requirements ∧
  Discv5.Baseline.Equal PeerTopicAt.X86_64.requirements ∧
  Discv5.Baseline.Equal IpCount.X86_64.requirements ∧
  Results (fun c s es u => Safe c es ∧ Same c s u.mem)

def TerminationClaim : Prop :=
  PeerIdx.X86_64.requirements.termination ∧
  Params.X86_64.requirements.termination ∧
  PeerTopicAt.X86_64.requirements.termination ∧
  IpCount.X86_64.requirements.termination ∧
  ∀ rights c s, Entry rights c s → ∃ es u, Execution rights c s es u ∧
    es.length ≤ instructionBound c.a.q ∧
    ∀ xs v, Execution rights c s xs v → v = u ∧ xs = es

def ConcurrencyClaim := Results (fun c s es t =>
  Safe c es ∧ ∀ other : Word → Prop, (∀ p, other p → ¬c.owned p) →
    ∀ p, other p → t.mem.read p = s.mem.read p)

def PublicTraceClaim : Prop :=
  ∀ c, ∃ es, ∀ rights s, Entry rights c s → ∀ xs u, Execution rights c s xs u → xs = es

def DisclosureClaim := PublicTraceClaim ∧ Results (fun c s _ u => Value c u ∧ Same c s u.mem)
def EffectsClaim := Results (fun c s es u =>
  Value c u ∧ Restored c s u ∧ Same c s u.mem ∧ Safe c es)

/-- Architectural timing counts retired instructions with public operands.
    Physical latency of the floating-point and division units is out of scope. -/
def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .mov .d _ _ | .lea .q _ _ | .push .q _ | .pop .q _
  | .call (.rel _) | .jmp (.rel _) | .jcc _ _ | .ret | .un .inc .q _
  | .bin .cmp .q _ _ | .bin .test .q _ _ | .bin .add .q _ _ | .bin .sub .q _ _
  | .bin .and .d _ _ | .bin .or .q _ _ | .bin .xor .d _ _
  | .shift .shr .q _ (.imm8 1) | .muldiv .div .q _
  | .vmovsld .q _ _ | .vmovsst .q _ _ | .vbin .xorpd _ _ | .vbin .orpd _ _
  | .varith .add .q _ _ | .varith .sub .q _ _ | .varith .mul .q _ _
  | .vcomis false .q _ _ | .vminmax false .q _ _ | .vcvtsi2 true true _ _ => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧
    PeerIdx.X86_64.requirements.timing ∧
    Params.X86_64.requirements.timing ∧
    PeerTopicAt.X86_64.requirements.timing ∧
    IpCount.X86_64.requirements.timing ∧
    PublicTraceClaim
  effects := EffectsClaim

end Libp2p.PeerScore.X86_64
