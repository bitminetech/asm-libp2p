import Models.YamuxEmitARM64Memory
import Requirements.YamuxEmitCalls
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def target (b : Word) : Job → Word
  | .header .. => yamux_headerBase b
  | .consume .. => chunk_takeBase b

def Args (v : Invocation) (s : State) :=
  s.pc = target v.base v.job ∧
  s.readReg64 .lr = v.back ∧ s.sp = v.stack ∧ s.status = .Running ∧
  s.readReg64 .x0 = v.first ∧ s.readReg64 .x1 = v.second ∧ s.readReg64 .x2 = v.third ∧
  (∀ r, v.job = .header r → s.readReg64 .x3 = v.buffers.args+24 ∧ s.readReg64 .x4 = v.buffers.args+32)

def Loaded (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .header _ => YamuxHeader.ARM64.Entry (yamux_headerBase v.base) s
  | .consume _ t => ChunkTake.ARM64.CallBoundary (chunk_takeBase v.base) s t

def CallRun (v : Invocation) (s u : State) : Prop :=
  match v.job with
  | .header _ => YamuxHeader.ARM64.Run (yamux_headerBase v.base) s u
  | .consume _ t => ChunkTake.ARM64.Run (chunk_takeBase v.base) s u t

def Child (v : Invocation) (s u : State) :=
  Args v s ∧ Loaded v s ∧ CallRun v s u

def Piece (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (s t : State) :=
  ∃ u, Segment b s
    (traceAt b a.state stack a.input a.output a.receipt q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.YamuxEmit.ARM64
