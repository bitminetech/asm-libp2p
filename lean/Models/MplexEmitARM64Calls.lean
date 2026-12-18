import Models.MplexEmitARM64Memory
import Requirements.MplexEmitCalls
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] placement

def target (b : Word) : Job → Word
  | .header .. => mplex_headerBase b
  | .consume .. => chunk_takeBase b

def Args (v : Invocation) (s : State) :=
  s.pc = target v.base v.job ∧
  s.readReg64 .lr = v.back ∧ s.sp = v.stack ∧ s.status = .Running ∧
  s.readReg64 .x0 = v.first ∧ s.readReg64 .x1 = v.second ∧ (∀ pos t, v.job = .consume pos t → s.readReg64 .x2 = v.third)

def Loaded (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .header _ => MplexHeader.ARM64.Entry (mplex_headerBase v.base) s
  | .consume _ t => ChunkTake.ARM64.CallBoundary (chunk_takeBase v.base) s t

def CallRun (v : Invocation) (s u : State) : Prop :=
  match v.job with
  | .header _ => MplexHeader.ARM64.Retires (mplex_headerBase v.base) s (MplexHeader.ARM64.publicTrace (mplex_headerBase v.base) s) u
  | .consume _ t => ChunkTake.ARM64.Run (chunk_takeBase v.base) s u t

def Child (v : Invocation) (s u : State) :=
  Args v s ∧ packed v (Memory.read64 s.mem) v.buffers.args ∧ Loaded v s ∧ CallRun v s u

def Piece (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (s t : State) :=
  ∃ u, Segment b s
    (traceAt b a.state stack a.input a.output a.receipt q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.MplexEmit.ARM64
