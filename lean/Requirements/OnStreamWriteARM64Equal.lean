import Models.OnStreamWriteARM64Contract

namespace Libp2p.OnStreamWrite.ARM64
open Arm64
open VarintLength.ARM64 (ambient)
attribute [local instance] AppStream.ARM64.fixedPlacement AppStream.ARM64.fixedStream
open scoped Classical

def timingSafe : Instr → Bool
  | .logicalShift .W64 .ANDS .xzr _ _ .LSL 0 | .bCond .HI _
  | .addSubShift .W64 .SUBS .xzr _ _ .LSL 0 => true
  | i => AppStream.ARM64.timingSafe i || StreamAbort.ARM64.timingSafe i

noncomputable def stages (q : Request) := startPath ++ selectPath q ++
  (if Active q ∧ Fits q then queuePath ++ [27] else []) ++
  (if Reject q then abortPath else []) ++ exitPath

def lookupTrace (b : Word) (s : State) (q : Request) :=
  AppStream.ARM64.fullTrace (b-80) (probe b s) q.row.streams

noncomputable def cost (b : Word) (s : State) (q : Request) :=
  (stages q).length + (lookupTrace b s q).length +
    (if Active q ∧ Fits q then (queueTrace b s q).length else 0) +
    (if Reject q then (abortTrace b s q).length else 0)

def PublicTraceClaim : Prop := ∀ b s t q bytes,
  CallBoundary b s q →
  let w := {q with queue := {q.queue with bytes := bytes}}
  q.queue.count = bytes.length → CallBoundary b t w →
  ptr s = ptr t → arg s = arg t → actions s = actions t → s.sp = t.sp →
  ∃ x y, Run b s x q ∧ Run b t y w ∧
    (stages q).map (event b s q) = (stages w).map (event b t w) ∧
    lookupTrace b s q = lookupTrace b t w ∧
    (Active q ∧ Fits q → queueTrace b s q = queueTrace b t w) ∧
    (Reject q → abortTrace b s q = abortTrace b t w)

def Results (post : Word → State → State → Request → Prop) : Prop :=
  ∀ b s q, CallBoundary b s q →
    ∃ t, Run b s t q ∧ post b s t q

def ReferenceClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _b s t q => Footprint s t q ∧ Discv5.Baseline.Equal AppStream.ARM64.requirements ∧
    Discv5.Baseline.Equal StreamQueue.ARM64.requirements ∧ Discv5.Baseline.Equal StreamAbort.ARM64.requirements)
def TerminationClaim : Prop :=
  Results (fun b s t q => cost b s q ≤ 2800 + 6*q.queue.count + 942*q.abort.reset.nodes.length ∧
    ∀ u, Run b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun b s t q => ptr t = 0 ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun b s t q => Preserved s t ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Baseline.arm64Image words
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ AppStream.ARM64.requirements.timing ∧
    StreamQueue.ARM64.requirements.timing ∧ StreamAbort.ARM64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnStreamWrite.ARM64
