import Models.PeerEvictX86_64Contract

namespace Libp2p.PeerEvict.X86_64
open X86
open PeerRelease.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Region Observation Within)

def Readable (s : Cpu) (q : Request) (p : Val) : Prop :=
  Region (frame s) 16 p ∨ Region s.regs.rsp 8 p ∨ Region s.regs.rdi 16 p ∨
    ∃ i < q.count, Region (peer s.regs.rdx i) 184 p

def Safe (b : Val) (s : Cpu) (q : Request) : Prop :=
  ∀ o ∈ events b s q, Within (Readable s q) (changed s q) o

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .bin .cmp .d _ _ | .jcc .a _
  | .imulr .q _ _ _ | .mov .q _ _ | .mov .d _ _ | .bin .cmp .q _ _ | .bin .add .q _ _ | .bin .xor .d _ _
  | .movx .zero .d .b _ _ | .un .inc .q _ | .un .dec .q _ | .lea .q _ _ | .bin .sub .q _ _
  | .call (.rel _) | .ret | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def PublicTraceClaim : Prop := ∀ rights b s t q,
  Boundary rights b s q → Boundary rights b t q →
  s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi → s.regs.rdx = t.regs.rdx → s.regs.rcx = t.regs.rcx →
  s.regs.rsp = t.regs.rsp →
  ∃ sf tf, Run rights b s sf q ∧ Run rights b t tf q ∧ events b s q = events b t q

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ t.mem.readSize .q s.regs.rcx = result q ∧ Best q 0 (selected q) ∧ t.mem = expected b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Frame s t)
def MemoryClaim : Prop :=
  Results (fun _r b s t q => Footprint s t q ∧ Safe b s q)
def TerminationClaim : Prop :=
  Results (fun r b s t q => (events b s q).length ≤ 13*q.count + 6*q.row.count + 32 ∧ ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0#64 ∧ t.mem.readSize .q s.regs.rcx = result q ∧ t.mem = expected b s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Frame s t ∧ t.mem = expected b s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal PeerRelease.X86_64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.PeerEvict.X86_64
