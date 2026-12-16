import Requirements.BehaviourPenaltyX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Models.ScoreDeliveryX86_64Contract

namespace Libp2p.ScoreDelivery.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .vmovg true .q _ _ | .vmovsld .q _ _ | .vmovsst .q _ _ | .varith .add .q _ _
  | .vcomis false .q _ _ | .jcc .p _ | .vbin .orpd _ _ | .vminmax false .q _ _
  | .mov .b _ _ | .movx .zero .q .b _ _ | .bin .test .d _ _ | .lea .q _ _
  | .imulr .q _ _ _ | .shift .shr .q _ (.imm8 32) | .shift .shl .q _ (.imm8 32) | .jcc .ae _
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .test .q _ _
  | .bin .cmp .q _ _ | .bin .and .q _ _ | .bin .or .q _ _ | .jcc .a _ | .jcc .b _ | .jcc .ne _ | .bin .xor .d _ _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | _ => false

def Execution (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  Segment r b s (events b s q) t

def FlagsResult (s t : Cpu) (q : Request) :=
  t.mxcsr = flags .x86_64 raiseBits q s.mxcsr

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Execution rights b s sf q ∧ Execution rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Execution r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ t.mem = result s q ∧ FlagsResult s t q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => ABI s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 49 ∧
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

end Libp2p.ScoreDelivery.X86_64
