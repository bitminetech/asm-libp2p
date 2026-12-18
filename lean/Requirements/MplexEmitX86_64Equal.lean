import Models.MplexEmitX86_64Contract
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


attribute [local instance] placement

/-- Division is restricted to the public stream ID and the constant radix ten. -/
def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .push .q _ | .pop .q _ | .lea .q _ _
  | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .and .q _ _
  | .bin .test .q _ _ | .bin .xor .d _ _
  | .bin .or .q _ _ | .bin .cmp .q _ _ | .bin .cmp .d _ _ | .bin .and .d _ _
  | .shift .shl .q _ (.imm8 3) | .cmov .ae .q _ _ | .un .dec .q _
  | .muldiv .div .q (.reg .rcx) | .un .inc .q _ | .bin .add .d _ _
  | .mov .d _ _ | .mov .b _ _ | .movx .zero .d .b _ _ | .jcc _ _ | .jmp (.rel _) | .call (.rel _) | .ret => true
  | _ => false

def Within (base stack input output result : Word) (q : Request) (a : Word) (n : Nat) :=
  (n = 8 ∧ ∃ k, Fits q k ∧ a = base+word k) ∨
  (∃ j, j+n ≤ 200 ∧ a = stack+word j) ∨
  (n = 8 ∧ (a = input ∨ a = input+8 ∨ a = input+16 ∨ a = input+24 ∨ a = result ∨ a = stack-8 ∨ a = stack+200)) ∨
  (∃ i, i+n ≤ span q ∧ a = output+word i)

def SiteSafe (base stack input output result : Word) (q : Request) (o : Observation) :=
  (∀ a n, o.read = some (a,n) → Within base stack input output result q a n) ∧
  (∀ a n, o.write = some (a,n) → Within base stack input output result q a n)

def Safe (b : Word) (s : Cpu) (q : Request) (e : Edge) :=
  ∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q e,
    SiteSafe (ptr s) (frame s) (arg s) (dst s) (receipt s) q o

def ChildBound (v : Invocation) (x : Cpu) : Prop :=
  match v.job with
  | .header _ => (MplexHeader.X86_64.publicTrace (mplex_headerBase v.base) x).length ≤ 181
  | .consume _ t => (ChunkTake.X86_64.events (chunk_takeBase v.base) x t).length ≤ 980 + 8*(ChunkTake.count t).toNat

def Bounded (r : Rights) (b : Word) (s : Cpu) (q : Request) (e : Edge) :=
  (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q e).length ≤ 288 ∧
  ∀ j, e.job q = some j → ∀ x y,
    Child r (instanceAt b s q e j) x y →
    ChildBound (instanceAt b s q e j) x

def SameChildTrace (v : Invocation) (x y : Cpu) : Prop :=
  match v.job with
  | .header _ => MplexHeader.X86_64.publicTrace (mplex_headerBase v.base) x =
      MplexHeader.X86_64.publicTrace (mplex_headerBase v.base) y
  | .consume _ t => ChunkTake.X86_64.events (chunk_takeBase v.base) x t =
      ChunkTake.X86_64.events (chunk_takeBase v.base) y t

def PublicTraceClaim : Prop := ∀ r b s t q initial,
  Boundary r b s q initial → Boundary r b t q initial →
  ptr s = ptr t → frame s = frame t → arg s = arg t → dst s = dst t → receipt s = receipt t →
  ∃ x y, Run r b s q initial x ∧ Run r b t q initial y ∧
    ∀ e ∈ route q initial, traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q e =
      traceAt b (ptr t) (frame t) (arg t) (dst t) (receipt t) q e ∧
      ∀ j, e.job q = some j → ∀ l m u v,
        Child r (instanceAt b s q e j) l m → Child r (instanceAt b t q e j) u v →
        SameChildTrace (instanceAt b s q e j) l u

def Results (post : Rights → Word → Cpu → Cpu → Request → Cursor → Prop) : Prop :=
  ∀ r b s q initial, Boundary r b s q initial → ∃ t, Run r b s q initial t ∧ post r b s t q initial

def ReferenceClaim := Results (fun _ _ s t q initial =>
  t.regs.rax = 0 ∧ Agree (scratch s) (outcome s q initial) t.mem ∧ Footprint s t q)
def ABIClaim := Results (fun _ _ s t _ _ => ChunkTake.X86_64.Preserved s t)
def MemoryClaim := Results (fun _ b s t q initial => Footprint s t q ∧
  (∀ e ∈ route q initial, Safe b s q e) ∧
  Discv5.Baseline.Equal (@MplexHeader.X86_64.placedRequirements placement) ∧
  Discv5.Baseline.Equal ChunkTake.X86_64.requirements)
def TerminationClaim := Results (fun r b s t q initial =>
  (route q initial).length ≤ budget q ∧
  (∀ e ∈ route q initial, Bounded r b s q e) ∧
  ∀ u, Run r b s q initial u → u = t)
def EffectsClaim := Results (fun _ _ s t q _ => ChunkTake.X86_64.Preserved s t ∧ Footprint s t q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  disclosure := ReferenceClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  timing := instructions.all timingSafe = true ∧
    (@MplexHeader.X86_64.placedRequirements placement).timing ∧
    ChunkTake.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MplexEmit.X86_64
