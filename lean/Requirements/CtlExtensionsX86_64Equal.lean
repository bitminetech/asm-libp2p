import Models.CtlExtensionsX86_64Contract

namespace Libp2p.CtlExtensions.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .bin .add .q _ _ | .bin .sub .q _ _ | .call (.rel _)
  | .bin .cmp .q _ _ | .bin .or .q _ _ | .bin .and .q _ _ | .bin .xor .d _ _ | .jcc .e _ | .jmp (.rel _) | .ret => true
  | .jcc .ae _ | .jcc .ne _ | .jcc .b _ | .bin .test .q _ _ => true
  | .movx .zero .d .b _ (.mem _) | .mov .b (.mem _) (.reg _) | .shift .shl .q (.reg _) .cl => true
  | .shift .shr .q (.reg _) (.imm8 3) => true
  | _ => false

def extra (b : Word) (s : Cpu) (_q : Request) := (BehaviourPenalty.X86_64.path 1).map (BehaviourPenalty.X86_64.eventAt (b+427) (s.regs.rsi+24) (s.regs.rsi + 32) s.regs.rsp)

def tracePair (b : Word) (s : Cpu) (q : Request) (xs : List Round) :=
  if repeated q then (penaltyPath.map (event b s q 0),extra b s q)
  else (events b s q xs,[])

def Execution (r : Rights) (b : Word) (s t : Cpu) (q : Request) (xs : List Round) :=
  Schedule q xs ∧
    if repeated q then
      ∃ u, Segment r b s (penaltyPath.map (event b s q 0)) u ∧
        BehaviourPenalty.X86_64.Run (b+427) u t ∧
        BehaviourPenalty.X86_64.callTrace (b+427) u = extra b s q
    else Segment r b s (events b s q xs) t ∧ t.rip = ret s

def ABI (b : Word) (s t : Cpu) (q : Request) :=
  if repeated q then (t.rip = ret s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
    ∃ u, Ready b s u q ∧ BehaviourPenalty.X86_64.Preserved u t)
  else Preserved s t

def FlagsResult (s t : Cpu) (q : Request) :=
  t.mxcsr = if repeated q then s.mxcsr ||| BehaviourPenalty.X86_64.stickyBits (increment .x86_64 q).2 else s.mxcsr

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rsp = t.regs.rsp →
  ∃ xs sf tf, Execution rights b s sf q xs ∧ Execution rights b t tf q xs ∧ tracePair b s q xs = tracePair b t q xs

def Results (post : Rights → Val → Cpu → Cpu → Request → List Round → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ xs t, Execution r b s t q xs ∧ post r b s t q xs

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q _ => t.regs.rax = 0 ∧ t.mem = result s q ∧ FlagsResult s t q )
def ABIClaim : Prop :=
  Results (fun _r b s t q _ => ABI b s t q)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q _ => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q xs => (tracePair b s q xs).1.length + (tracePair b s q xs).2.length ≤ 24 + 580 * (q.input.length+1) ∧
    ∀ ys u, Execution r b s u q ys → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r _b s t q _ => t.regs.rax = 0 ∧ t.mem = result s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q _ => ABI b s t q ∧ FlagsResult s t q ∧ t.mem = result s q)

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

end Libp2p.CtlExtensions.X86_64
