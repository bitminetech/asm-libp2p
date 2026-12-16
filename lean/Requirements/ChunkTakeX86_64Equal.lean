import Requirements.HeapFreeX86_64Equal
import Models.ChunkTakeX86_64Contract

namespace Libp2p.ChunkTake.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .movx .zero .d .b _ _ | .mov .b _ _ | .un .inc .q _ | .un .dec .q _
  | .jcc _ _ | .jmp (.rel _) | .imulr .q _ _ (some _) | .lea .q _ _ | .shift .shr .q _ (.imm8 _)
  | .bin .cmp .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _) | .ret => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp → s.regs.rdx = t.regs.rdx →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ Outcome q ∧ HeapFree.Outcome q.heap ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r b s t q => Footprint s t q ∧
    (complete q → ∀ u, u.regs.rdi = s.regs.rdi → u.regs.rsi = s.regs.rsi → u.regs.rsp = frame s →
      HeapFree.X86_64.Safe u q.heap (middle b s q)))
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 980 + 8*(count q).toNat ∧ (HeapFree.reference q.heap).length ≤ 108 ∧ ∀ u, Run r b s u q → u = t)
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
  timing := instructions.all timingSafe = true ∧ HeapFree.X86_64.instructions.all HeapFree.X86_64.timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ChunkTake.X86_64
