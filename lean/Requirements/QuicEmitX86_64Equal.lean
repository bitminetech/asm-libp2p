import Models.QuicEmitX86_64Contract
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .mov .q _ _ | .push .q _ | .pop .q _ | .lea .q _ _
  | .bin .add .q _ _ | .bin .sub .q _ _ | .bin .and .q _ _
  | .bin .test .q _ _ | .bin .xor .d _ _
  | .bin .or .q _ _ | .bin .cmp .q _ _ | .bin .cmp .d _ _ | .bin .and .d _ _
  | .mov .d _ _ | .cmov .a .q _ _ | .jcc _ _ | .jmp (.rel _) | .call (.rel _) | .ret => true
  | _ => false

def Within (base stack input output : Word) (q : Request) (a : Word) :=
  (∃ k, Fits q k ∧ a = base+word k) ∨
  (∃ j, j%8 = 0 ∧ j+8 ≤ 120 ∧ a = stack+word j) ∨
  a = input ∨ a = input+8 ∨ a = output ∨ a = stack-8 ∨ a = stack+120

def SiteSafe (base stack input output : Word) (q : Request) (o : Observation) :=
  (∀ a n, o.read = some (a,n) → n = 8 ∧ Within base stack input output q a) ∧
  (∀ a n, o.write = some (a,n) → n = 8 ∧ Within base stack input output q a)

def Safe (b : Word) (s : Cpu) (q : Request) (e : Edge) :=
  ∀ o ∈ traceAt b (ptr s) (frame s) (arg s) (dst s) q e,
    SiteSafe (ptr s) (frame s) (arg s) (dst s) q o

def ChildBound (v : Invocation) (x : Cpu) : Prop :=
  match v.job with
  | .reset t => (QReset.X86_64.fullTrace (qresetBase v.base) x t).length ≤ 64
  | .reserve t => (QEvent.X86_64.callTrace (qeventBase v.base) x t).length ≤ 64
  | .handle => (StreamHandle.X86_64.trace (stream_handleBase v.base) x v.q.pick).length ≤ 64
  | .room _ => (ShellRoom.X86_64.callTrace (qroomBase v.base) x).length ≤ 64
  | .consume _ t => (ChunkTake.X86_64.events (chunk_takeBase v.base) x t).length ≤ 980 + 8*(ChunkTake.count t).toNat

def Bounded (r : Rights) (b : Word) (s : Cpu) (q : Request) (e : Edge) :=
  (traceAt b (ptr s) (frame s) (arg s) (dst s) q e).length ≤ 28 ∧
  ∀ j, e.job q = some j → ∀ x y,
    Child r (instanceAt b s q e j) x y →
    ChildBound (instanceAt b s q e j) x

def SameChildTrace (v : Invocation) (x y : Cpu) : Prop :=
  match v.job with
  | .reset t => QReset.X86_64.fullTrace (qresetBase v.base) x t =
      QReset.X86_64.fullTrace (qresetBase v.base) y t
  | .reserve t => QEvent.X86_64.callTrace (qeventBase v.base) x t =
      QEvent.X86_64.callTrace (qeventBase v.base) y t
  | .handle => StreamHandle.X86_64.trace (stream_handleBase v.base) x v.q.pick =
      StreamHandle.X86_64.trace (stream_handleBase v.base) y v.q.pick
  | .room _ => ShellRoom.X86_64.callTrace (qroomBase v.base) x =
      ShellRoom.X86_64.callTrace (qroomBase v.base) y
  | .consume _ t => ChunkTake.X86_64.events (chunk_takeBase v.base) x t =
      ChunkTake.X86_64.events (chunk_takeBase v.base) y t

def PublicTraceClaim : Prop := ∀ r b s t q initial,
  Boundary r b s q initial → Boundary r b t q initial →
  ptr s = ptr t → frame s = frame t → arg s = arg t → dst s = dst t →
  ∃ x y, Run r b s q initial x ∧ Run r b t q initial y ∧
    ∀ e ∈ route q initial, traceAt b (ptr s) (frame s) (arg s) (dst s) q e =
      traceAt b (ptr t) (frame t) (arg t) (dst t) q e ∧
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
  Discv5.Baseline.Equal QReset.X86_64.requirements ∧
  Discv5.Baseline.Equal QEvent.X86_64.requirements ∧
  Discv5.Baseline.Equal StreamHandle.X86_64.requirements ∧
  Discv5.Baseline.Equal QRoom.X86_64.requirements ∧
  Discv5.Baseline.Equal ChunkTake.X86_64.requirements)
def TerminationClaim := Results (fun r b s t q initial =>
  (route q initial).length ≤ budget initial ∧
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
    QReset.X86_64.requirements.timing ∧
    QEvent.X86_64.requirements.timing ∧
    StreamHandle.X86_64.requirements.timing ∧
    QRoom.X86_64.requirements.timing ∧
    ChunkTake.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.QuicEmit.X86_64
