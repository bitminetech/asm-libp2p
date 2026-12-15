import Requirements.HeapFreeX86_64Equal
import Models.PBBytesX86_64Contract

namespace Libp2p.PBBytes.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .un .inc .q _ | .un .dec .q _ | .movx .zero .d .b _ _ | .shift .shr .q _ (.imm8 _) | .shift .shl .q _ (.imm8 _)
  | .mov .b _ _ | .movx .zero .q .b _ _ | .bin .test .d _ _ | .lea .q _ _
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .test .q _ _
  | .bin .cmp .q _ _ | .bin .and .q _ _ | .bin .or .q _ _ | .jcc .a _ | .jcc .b _ | .jcc .ne _ | .bin .xor .d _ _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q w,
  Boundary rights b s q → Boundary rights b t w → Public q w →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp → out s = out t →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf w ∧ events b s q = events b t w

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ t.mem = result s q ∧ (reference q).length = q.total)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 200 + 8*q.count ∧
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

end Libp2p.PBBytes.X86_64
