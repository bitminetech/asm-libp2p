import Models.HeapAllocX86_64Contract

namespace Libp2p.HeapAlloc.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .bin .xor .d _ _ | .un .dec .q _ | .un .inc .q _ | .shift .shr .q _ (.imm8 _) | .jcc .ae _ | .jcc .a _ => true
  | .bin .test .q _ _ | .shift .shl .q _ .cl | .cmov .b .q _ _
  | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .add .q _ _ | .bin .xor .q _ _
  | .lea .q _ _ | .bin .sub .q _ _ | .ret | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp → out s = out t →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0#64 ∧ Outcome q ∧ t.mem = result s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r b s t q => Footprint s t q ∧ Safe s q (events b s q))
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 2600 ∧ ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0#64 ∧ t.mem = result s q)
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

end Libp2p.HeapAlloc.X86_64
