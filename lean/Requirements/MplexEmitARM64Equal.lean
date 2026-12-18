import Models.MplexEmitARM64Contract
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


attribute [local instance] placement

/-- Division is restricted to the public stream ID and the constant radix ten. -/
def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _ | .str .X64 _ _
  | .dataProc2 .W64 .UDIV .x11 .x9 .x12 | .dataProc3 .W64 .MSUB .x13 .x11 .x12 .x9
  | .addSubImm .W64 _ _ _ _ false | .addSubShift .W64 _ _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .logicalShift .W64 .AND _ _ _ .LSL 0
  | .moveWide .W64 .MOVZ _ _ _ | .logicalImm .W64 _ _ _ _
  | .condSelect .W64 .CSEL _ _ _ .CC | .bCond _ _ | .cbz .W64 _ _ _
  | .ldr .W32 .B8 false _ _ | .str .B8 _ _ | .bitfield .W64 .UBFM .x1 .x24 61 60
  | .condSelect .W64 .CSEL _ _ _ .NE | .b _ | .bl _ | .ret .lr => true
  | _ => false

def Within (base stack input output result : Word) (q : Request) (a : Word) (n : Nat) :=
  (n = 8 ∧ ∃ k, Fits q k ∧ a = base+word k) ∨
  (∃ j, j+n ≤ 208 ∧ a = stack+word j) ∨
  (n = 8 ∧ (a = input ∨ a = input+8 ∨ a = input+16 ∨ a = input+24 ∨ a = result)) ∨
  (∃ i, i+n ≤ span q ∧ a = output+word i)

def SiteSafe (base stack input output result : Word) (q : Request) (o : Observation) :=
  ∀ a ∈ o.2, match a with
    | .read p n | .write p n => Within base stack input output result q p n

def Safe (b : Word) (s : State) (q : Request) (e : Edge) :=
  ∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q e,
    SiteSafe (ptr s) (frame s) (arg s) (dst s) (receipt s) q o

def ChildBound (v : Invocation) (x : State) : Prop :=
  match v.job with
  | .header _ => (MplexHeader.ARM64.publicTrace (mplex_headerBase v.base) x).length ≤ 140
  | .consume _ t => (ChunkTake.ARM64.events (chunk_takeBase v.base) x t).length ≤ 980 + 8*(ChunkTake.count t).toNat

def Bounded (b : Word) (s : State) (q : Request) (e : Edge) :=
  (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q e).length ≤ 288 ∧
  ∀ j, e.job q = some j → ∀ x y,
    Child (instanceAt b s q e j) x y →
    ChildBound (instanceAt b s q e j) x

def SameChildTrace (v : Invocation) (x y : State) : Prop :=
  match v.job with
  | .header _ => MplexHeader.ARM64.publicTrace (mplex_headerBase v.base) x =
      MplexHeader.ARM64.publicTrace (mplex_headerBase v.base) y
  | .consume _ t => ChunkTake.ARM64.events (chunk_takeBase v.base) x t =
      ChunkTake.ARM64.events (chunk_takeBase v.base) y t

def PublicTraceClaim : Prop := ∀ b s t q initial,
  Boundary b s q initial → Boundary b t q initial →
  ptr s = ptr t → frame s = frame t → arg s = arg t → dst s = dst t → receipt s = receipt t →
  ∃ x y, Run b s q initial x ∧ Run b t q initial y ∧
    ∀ e ∈ route q initial, traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q e =
      traceAt b (ptr t) (frame t) (arg t) (dst t) (receipt t) q e ∧
      ∀ j, e.job q = some j → ∀ l m u v,
        Child (instanceAt b s q e j) l m → Child (instanceAt b t q e j) u v →
        SameChildTrace (instanceAt b s q e j) l u

def Results (post : Word → State → State → Request → Cursor → Prop) : Prop :=
  ∀ b s q initial, Boundary b s q initial → ∃ t, Run b s q initial t ∧ post b s t q initial

def ReferenceClaim := Results (fun _ s t q initial =>
  t.readReg64 .x0 = 0 ∧ Agree (scratch s) (outcome s q initial) t.mem ∧ Footprint s t q)
def ABIClaim := Results (fun _ s t _ _ => ChunkTake.ARM64.Preserved s t)
def MemoryClaim := Results (fun b s t q initial => Footprint s t q ∧
  (∀ e ∈ route q initial, Safe b s q e) ∧
  Discv5.Baseline.Equal (@MplexHeader.ARM64.placedRequirements placement) ∧
  Discv5.Baseline.Equal ChunkTake.ARM64.requirements)
def TerminationClaim := Results (fun b s t q initial =>
  (route q initial).length ≤ budget q ∧
  (∀ e ∈ route q initial, Bounded b s q e) ∧
  ∀ u, Run b s q initial u → u = t)
def EffectsClaim := Results (fun _ s t q _ => ChunkTake.ARM64.Preserved s t ∧ Footprint s t q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  disclosure := ReferenceClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  timing := instructions.all timingSafe = true ∧
    (@MplexHeader.ARM64.placedRequirements placement).timing ∧
    ChunkTake.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.MplexEmit.ARM64
