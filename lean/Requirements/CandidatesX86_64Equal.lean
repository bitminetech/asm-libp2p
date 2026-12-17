import Models.CandidatesX86_64Route

namespace Libp2p.Candidates.X86_64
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
  | .imulr .q _ (.reg _) (some 184) => true
  | .lea .q _ _ => true
  | _ => false

def Run (r : Rights) (b : Word) (s t : Cpu) (_q : Request) :=
  ∃ trace, Segment r b s trace t ∧ t.rip = ret s

def PublicTraceClaim : Prop := ∀ r b s t q,
  Boundary r b s q → Boundary r b t q →
  ptr s = ptr t → arg s = arg t → peers s = peers t → column s = column t → s.regs.rsp = t.regs.rsp →
  ∃ x y, Run r b s x q ∧ Run r b t y q ∧
    Segment r b s (events b s q) x ∧ Segment r b t (events b t q) y ∧
    events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def Output (s t : Cpu) (q : Request) :=
  t.mem.readSize .q (arg s) = word (reference q).length ∧
  Packed t.mem (ptr s) (reference q) ∧ Footprint s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0#64 ∧ Output s t q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (∀ u, Run r b s u q → u = t) ∧
    Segment r b s (events b s q) t ∧ (events b s q).length ≤ 10 + 96 * q.count)
def DisclosureClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0#64 ∧ Output s t q)
def EffectsClaim : Prop :=
  Results (fun _r _b s t q => Preserved s t ∧ Output s t q)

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

end Libp2p.Candidates.X86_64
