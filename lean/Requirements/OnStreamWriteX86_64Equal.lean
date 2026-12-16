import Models.OnStreamWriteX86_64Contract

namespace Libp2p.OnStreamWrite.X86_64
open X86
open PeerRelease.X86_64 (Rights)
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open scoped Classical

def timingSafe (i : Instr) : Bool :=
  match i.op with
  | .lea .q _ _ | .jcc .a _ => true
  | _ => StreamAbort.X86_64.timingSafe i

noncomputable def stages (q : Request) := startPath ++ selectPath q ++
  (if Active q ∧ Fits q then queuePath ++ [27,28] else []) ++
  (if Reject q then abortPath else []) ++ exitPath

def lookupTrace (b : Word) (s : Cpu) (q : Request) :=
  AppStream.X86_64.trace (b+208) (probe b s) q.row.streams

noncomputable def cost (b : Word) (s : Cpu) (q : Request) :=
  (stages q).length + (lookupTrace b s q).length +
    (if Active q ∧ Fits q then (queueTrace b s q).length else 0) +
    (if Reject q then (abortTrace b s q).length else 0)

def PublicTraceClaim : Prop := ∀ r b s t q bytes,
  Boundary r b s q →
  let w := {q with queue := {q.queue with bytes := bytes}}
  q.queue.count = bytes.length → Boundary r b t w →
  ptr s = ptr t → arg s = arg t → actions s = actions t → s.regs.rsp = t.regs.rsp →
  ∃ x y, Run r b s x q ∧ Run r b t y w ∧
    (stages q).map (event b s q) = (stages w).map (event b t w) ∧
    lookupTrace b s q = lookupTrace b t w ∧
    (Active q ∧ Fits q → queueTrace b s q = queueTrace b t w) ∧
    (Reject q → abortTrace b s q = abortTrace b t w)

def Results (post : Rights → Word → Cpu → Cpu → Request → Prop) : Prop :=
  ∀ r b s q, Boundary r b s q →
    ∃ t, Run r b s t q ∧ post r b s t q

def ReferenceClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ Outcome q ∧ t.mem = result b s q)
def ABIClaim : Prop :=
  Results (fun _r _b s t _q => Preserved s t)
def MemoryClaim : Prop :=
  Results (fun _r _b s t q => Footprint s t q ∧ Discv5.Baseline.Equal AppStream.X86_64.requirements ∧
    Discv5.Baseline.Equal StreamQueue.X86_64.requirements ∧ Discv5.Baseline.Equal StreamAbort.X86_64.requirements)
def TerminationClaim : Prop :=
  Results (fun r b s t q => cost b s q ≤ 2800 + 6*q.queue.count + 942*q.abort.reset.nodes.length ∧
    ∀ u, Run r b s u q → u = t)
def DisclosureClaim : Prop :=
  Results (fun _r b s t q => t.regs.rax = 0 ∧ t.mem = result b s q)
def EffectsClaim : Prop :=
  Results (fun _r b s t q => Preserved s t ∧ t.mem = result b s q)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := instructions.all timingSafe = true ∧ AppStream.X86_64.requirements.timing ∧
    StreamQueue.X86_64.requirements.timing ∧ StreamAbort.X86_64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnStreamWrite.X86_64
