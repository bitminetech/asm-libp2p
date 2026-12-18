import Models.QuicEmitARM64Contract
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement

def timingSafe : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _ | .str .X64 _ _
  | .addSubImm .W64 _ _ _ _ false | .addSubShift .W64 _ _ _ _ .LSL 0
  | .logicalShift .W64 .ORR _ _ _ .LSL 0 | .logicalShift .W64 .AND _ _ _ .LSL 0
  | .moveWide .W64 .MOVZ _ _ _ | .logicalImm .W64 _ _ _ _
  | .condSelect .W64 .CSEL _ _ _ .CC | .bCond _ _ | .cbz .W64 _ _ _
  | .b _ | .bl _ | .ret .lr => true
  | _ => false

def Within (base stack input output : Word) (q : Request) (a : Word) :=
  (∃ k, Fits q k ∧ a = base+word k) ∨
  (∃ j, j%8 = 0 ∧ j+8 ≤ 128 ∧ a = stack+word j) ∨
  a = input ∨ a = input+8 ∨ a = output

def SiteSafe (base stack input output : Word) (q : Request) (o : Observation) :=
  ∀ a ∈ o.2, match a with
    | .read p n | .write p n => n = 8 ∧ Within base stack input output q p

def Safe (b : Word) (s : State) (q : Request) (e : Edge) :=
  ∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q e,
    SiteSafe (ptr s) (frame s) (arg s) (dst s) q o

def ChildBound (v : Invocation) (x : State) : Prop :=
  match v.job with
  | .reset t => (QReset.ARM64.fullTrace (qresetBase v.base) x t).length ≤ 64
  | .reserve t => (QEvent.ARM64.callTrace (qeventBase v.base) x t).length ≤ 64
  | .handle => (StreamHandle.ARM64.fullTrace (stream_handleBase v.base) x v.q.pick).length ≤ 64
  | .room _ => (ShellRoom.ARM64.callTrace (qroomBase v.base) x).length ≤ 64
  | .consume _ t => (ChunkTake.ARM64.events (chunk_takeBase v.base) x t).length ≤ 980 + 8*(ChunkTake.count t).toNat

def Bounded (b : Word) (s : State) (q : Request) (e : Edge) :=
  (traceAt b (ptr s) (frame s) (arg s) (dst s) q e).length ≤ 28 ∧
  ∀ j, e.job q = some j → ∀ x y,
    Child (instanceAt b s q e j) x y →
    ChildBound (instanceAt b s q e j) x

def SameChildTrace (v : Invocation) (x y : State) : Prop :=
  match v.job with
  | .reset t => QReset.ARM64.fullTrace (qresetBase v.base) x t =
      QReset.ARM64.fullTrace (qresetBase v.base) y t
  | .reserve t => QEvent.ARM64.callTrace (qeventBase v.base) x t =
      QEvent.ARM64.callTrace (qeventBase v.base) y t
  | .handle => StreamHandle.ARM64.fullTrace (stream_handleBase v.base) x v.q.pick =
      StreamHandle.ARM64.fullTrace (stream_handleBase v.base) y v.q.pick
  | .room _ => ShellRoom.ARM64.callTrace (qroomBase v.base) x =
      ShellRoom.ARM64.callTrace (qroomBase v.base) y
  | .consume _ t => ChunkTake.ARM64.events (chunk_takeBase v.base) x t =
      ChunkTake.ARM64.events (chunk_takeBase v.base) y t

def PublicTraceClaim : Prop := ∀ b s t q initial,
  Boundary b s q initial → Boundary b t q initial →
  ptr s = ptr t → frame s = frame t → arg s = arg t → dst s = dst t →
  ∃ x y, Run b s q initial x ∧ Run b t q initial y ∧
    ∀ e ∈ route q initial, traceAt b (ptr s) (frame s) (arg s) (dst s) q e =
      traceAt b (ptr t) (frame t) (arg t) (dst t) q e ∧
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
  Discv5.Baseline.Equal QReset.ARM64.requirements ∧
  Discv5.Baseline.Equal QEvent.ARM64.requirements ∧
  Discv5.Baseline.Equal StreamHandle.ARM64.requirements ∧
  Discv5.Baseline.Equal QRoom.ARM64.requirements ∧
  Discv5.Baseline.Equal ChunkTake.ARM64.requirements)
def TerminationClaim := Results (fun b s t q initial =>
  (route q initial).length ≤ budget initial ∧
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
    QReset.ARM64.requirements.timing ∧
    QEvent.ARM64.requirements.timing ∧
    StreamHandle.ARM64.requirements.timing ∧
    QRoom.ARM64.requirements.timing ∧
    ChunkTake.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QuicEmit.ARM64
