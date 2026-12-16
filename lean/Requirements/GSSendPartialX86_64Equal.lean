import Requirements.GSRpcX86_64Equal
import Requirements.GSPushX86_64Equal
import Models.GSSendPartialX86_64Run

namespace Libp2p.GSSendPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .bin .or .q _ _ | .shift .shl .q _ (.imm8 _)
  | .movx .zero .d .b _ _ | .mov .b _ _ | .un .inc .q _ | .un .dec .q _
  | .jcc _ _ | .jmp (.rel _) | .imulr .q _ _ (some _) | .lea .q _ _ | .shift .shr .q _ (.imm8 _)
  | .bin .cmp .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _) | .ret => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp → eventPtr s = eventPtr t →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q) ∧
    Discv5.Baseline.Equal GSRpc.X86_64.requirements ∧ Discv5.Baseline.Equal GSPush.X86_64.requirements
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 9000 + 8*(payload q).length ∧ ∀ u, Run r b s u q → u = t)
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
  timing := instructions.all timingSafe = true ∧ GSRpc.X86_64.requirements.timing ∧
    GSPush.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.GSSendPartial.X86_64
