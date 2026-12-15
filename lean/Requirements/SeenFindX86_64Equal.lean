import Models.SeenFindX86_64Contract

namespace Libp2p.SeenFind.X86_64
open X86
open IdxFind (Request DataAt cell record proposal SameLayout)
open IdxFind.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Region Observation Within)

def Writable (s : Cpu) (p : Val) : Prop :=
  Region (frame s) 32 p ∨ Region s.regs.rdx 8 p

def Readable (s : Cpu) (q : Request) (p : Val) : Prop :=
  Writable s p ∨ Region s.regs.rsp 8 p ∨ Region s.regs.rsi 80 p ∨ Region s.regs.rdi q.extent p

def Safe (b : Val) (s : Cpu) (q : Request) : Prop :=
  ∀ o ∈ events b s q, Within (Readable s q) (Writable s) o

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .bin .test .q _ _ | .cmov .e .q _ _
  | .imulr .q _ _ none | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .add .q _ _ | .bin .xor .d _ _
  | .movx .zero .d .b _ _ | .un .inc .q _ | .un .dec .q _ | .lea .q _ _ | .bin .sub .q _ _
  | .call (.rel _) | .ret | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q r,
  Boundary rights b s q → Boundary rights b t r → SameLayout q r →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf r ∧ events b s q = events b t r

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r _b s t q => t.regs.rax = 0#64 ∧ t.mem.readSize .q s.regs.rdx = reference q ∧ Outcome q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Frame s t)
def MemoryClaim : Prop :=
  Results (fun _r b s t q => Footprint s t ∧ Safe b s q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ (10*q.count+22)*q.entries.length + 40 ∧ ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ t.mem.readSize .q s.regs.rdx = reference q ∧ t.mem = expected b s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Frame s t ∧ t.mem = expected b s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal IdxFind.X86_64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.SeenFind.X86_64
