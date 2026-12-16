import Requirements.IdxDelX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Models.SeenExpireX86_64Contract

namespace Libp2p.SeenExpire.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .bin .and .q _ _ | .shift .sar .q _ (.imm8 _) | .imulr .q _ _ (some _)
  | .jcc _ _ | .jmp (.rel _) | .bin .cmp .q _ _ | .bin .test .q _ _ | .bin .xor .d _ _
  | .mov .q _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _) | .ret => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp → s.regs.rcx = t.regs.rcx →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q ∧
    (q.rows = [] → t.mem = spills s))
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 16 + (32 + 1000 * (2*q.cfg.capacity)) * q.rows.length ∧
    ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q)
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
    SeenDropTail.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.SeenExpire.X86_64
