import Models.ConnOutX86_64Contract

namespace Libp2p.ConnOut.X86_64
open X86
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region Within)

def localTrace (b : Val) (s : Cpu) (q : Request) :=
  initial b s ++ between b s ++ afterCall b s q

def Safe (b : Val) (s : Cpu) (q : Request) : Prop :=
  ∀ o ∈ localTrace b s q, Within (fun a => stackByte s a ∨ Region s.regs.rsp 8 a) (changed s q) o

/-- The five ordered trace segments include every nested retirement. -/
structure Path where
  entry : List Observation
  encode : List Observation
  middle : List Observation
  reserve : List NoiseOut.X86_64.Event
  exit : List Observation

def Path.count (p : Path) :=
  p.entry.length + p.encode.length + p.middle.length + p.reserve.length + p.exit.length

def Observed (rights : Rights) (b : Val) (s t : Cpu) (q : Request) (path : Path) : Prop :=
  ∃ a u c v, Segment rights b s (initial b s) a ∧ MsPut.X86_64.Boundary rights (b-1648) a q.message ∧
    MsPut.X86_64.Run rights (b-1648) a u q.message ∧ Segment rights b u (between b s) c ∧
    NoiseOut.X86_64.Entry (b-15328) c ∧ NoiseOut.X86_64.Run (b-15328) c v ∧
    Segment rights b v (afterCall b s q) t ∧
    path = ⟨initial b s,MsPut.X86_64.events (b-1648) a q.message,between b s,
      NoiseOut.X86_64.callTrace (b-15328) c,afterCall b s q⟩

def PublicTraceClaim : Prop := ∀ rights b s t q r, Boundary rights b s q → Boundary rights b t r →
  SamePublic q r → s.regs.rdi = t.regs.rdi → s.regs.rsi = t.regs.rsi →
  s.regs.rdx = t.regs.rdx → s.regs.rsp = t.regs.rsp →
  ∃ l u path, Observed rights b s l q path ∧ Observed rights b t u r path

def Results (post : Rights → Val → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ rights b s q, Boundary rights b s q → ∃ t, Run rights b s t q ∧ post rights b s t q

def ReferenceClaim : Prop := Results (fun _ b s t q =>
  t.regs.rax = status q ∧ t.mem = expected b s q ∧
  (fits q → status q = 0 ∧ ∃ next, reservation q = .reserved q.used next ∧
    NoiseOut.Valid next ∧ next.used = q.used + (wire q).length) ∧
  (¬ fits q → status q = 1 ∧ ∀ a, connByte s a → t.mem.read a = s.mem.read a))

def ABIClaim : Prop := Results (fun _ _ s t _ => Preserved s t)
def MemoryClaim : Prop := Results (fun _ b s t q => Footprint s t q ∧ Safe b s q)
def TerminationClaim : Prop := Results (fun rights b s t q =>
  (∃ path, Observed rights b s t q path ∧ path.count ≤ 12*q.message.count + 70) ∧
    ∀ u, Run rights b s u q → u = t)
def EffectsClaim : Prop := Results (fun _ b s t q => Preserved s t ∧ t.mem = expected b s q)
def DisclosureClaim : Prop := Results (fun _ b s t q =>
  t.regs.rax = status q ∧ t.mem = expected b s q ∧ Kept s t)

def timingSafe (instruction : Instr) : Bool :=
  match instruction.op with
  | .mov .q _ _ | .mov .d _ _ | .mov .b _ _ | .bin .cmp .q _ _ | .bin .add .q _ _
  | .bin .test .q _ _ | .movx .zero .q .b _ _ | .lea .q _ _ | .bin .sub .q _ _
  | .call (.rel _) | .ret | .jmp (.rel _) | .jcc .e _ | .jcc .ne _ => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim ∧ Discv5.Baseline.Equal MsPut.X86_64.requirements ∧
    Discv5.Baseline.Equal NoiseOut.X86_64.requirements
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ConnOut.X86_64
