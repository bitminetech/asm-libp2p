import Requirements.BehaviourPenaltyX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Models.ScoreInvalidX86_64Contract

namespace Libp2p.ScoreInvalid.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .b _ _ | .movx .zero .q .b _ _ | .bin .test .d _ _ | .lea .q _ _
  | .imulr .q _ _ _ | .shift .shr .q _ (.imm8 32) | .shift .shl .q _ (.imm8 32) | .jcc .ae _
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .test .q _ _
  | .bin .cmp .q _ _ | .bin .and .q _ _ | .bin .or .q _ _ | .jcc .a _ | .jcc .b _ | .jcc .ne _ | .bin .xor .d _ _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | _ => false

def extra (b : Word) (s : Cpu) (q : Request) := (BehaviourPenalty.X86_64.path 1).map (BehaviourPenalty.X86_64.eventAt (b+92) (s.regs.rsi+16) (cell s.regs.rdi q) s.regs.rsp)

def events (b : Word) (s : Cpu) (q : Request) :=
  (visits b s q, if active q then extra b s q else [])

def Execution (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ u, Segment r b s (visits b s q) u ∧
    if active q then BehaviourPenalty.X86_64.Run (b+92) u t ∧
      BehaviourPenalty.X86_64.callTrace (b+92) u = extra b s q else t = u

def ABI (b : Word) (s t : Cpu) (q : Request) :=
  if active q then (t.rip = ret s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
    ∃ u, Ready b s u q ∧ BehaviourPenalty.X86_64.Preserved u t)
  else Preserved s t

def FlagsResult (s t : Cpu) (q : Request) :=
  t.mxcsr = if active q then s.mxcsr ||| BehaviourPenalty.X86_64.stickyBits (increment .x86_64 q).2 else s.mxcsr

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
  Results (fun _r b s t q => ABI b s t q)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).1.length + (events b s q).2.length ≤ 40 ∧
    ∀ u, Execution r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => ABI b s t q ∧ FlagsResult s t q ∧ t.mem = result s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
    ++ BehaviourPenalty.X86_64.requirements.image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ BehaviourPenalty.X86_64.TimingClaim ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreInvalid.X86_64
