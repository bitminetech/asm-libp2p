import Requirements.HeapFreeX86_64Equal
import Models.IdxDelX86_64Schedule

namespace Libp2p.IdxDel.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .imulr .q _ _ _ | .bin .test .q _ _ | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .add .q _ _ | .bin .xor .d _ _
  | .movx .zero .d .b _ _ | .un .inc .q _ | .un .dec .q _ | .lea .q _ _ | .bin .sub .q _ _
  | .ret | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | .bin .xor .q _ _ | .shift .shr .q _ (.imm8 63) | .cmov .ae .q _ _
  | .jcc .be _ | .jcc .a _ | .jcc .b _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ t.mem = result s q ∧
    ((∀ x ∈ q.entries, x.index ≠ q.target.index) → t.mem = s.mem))
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 1000 * q.slots ∧
    ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _r _b s t q => Preserved s t ∧ t.mem = result s q)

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

end Libp2p.IdxDel.X86_64
