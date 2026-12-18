import Models.QuicEmitARM64Memory
import Requirements.QuicEmitCalls
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

local instance : StreamHandle.ARM64.Placement := stream_handlePlacement

def target (b : Word) : Job → Word
  | .reset .. => qresetBase b
  | .reserve .. => qeventBase b
  | .handle => stream_handleBase b
  | .room .. => qroomBase b
  | .consume .. => chunk_takeBase b

def second (v : Invocation) := v.buffers.args

def third (v : Invocation) := v.third

def Args (v : Invocation) (s : State) :=
  s.pc = target v.base v.job ∧
  s.readReg64 .lr = v.back ∧ s.sp = v.stack ∧ s.status = .Running ∧
  s.readReg64 .x0 = v.first ∧ s.readReg64 .x1 = second v ∧ (∀ a, third v = some a → s.readReg64 .x2 = a)

def Loaded (v : Invocation) (s : State) : Prop :=
  match v.job with
  | .reset t => QReset.ARM64.Entry (qresetBase v.base) s t
  | .reserve t => QEvent.ARM64.Entry (qeventBase v.base) s t
  | .handle => StreamHandle.ARM64.Entry (stream_handleBase v.base) s v.q.extent v.q.pick
  | .room head => ShellRoom.ARM64.Entry (qroomBase v.base) s ∧ ShellRoom.ARM64.header s = head
  | .consume _ t => ChunkTake.ARM64.CallBoundary (chunk_takeBase v.base) s t

def CallRun (v : Invocation) (s u : State) : Prop :=
  match v.job with
  | .reset t => QReset.ARM64.Run (qresetBase v.base) s t u
  | .reserve t => QEvent.ARM64.Run (qeventBase v.base) s t u
  | .handle => StreamHandle.ARM64.Run (stream_handleBase v.base) s v.q.pick u
  | .room _ => ShellRoom.ARM64.Run (qroomBase v.base) s u
  | .consume _ t => ChunkTake.ARM64.Run (chunk_takeBase v.base) s u t

def Child (v : Invocation) (s u : State) :=
  Args v s ∧ Loaded v s ∧ CallRun v s u

def Piece (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (s t : State) :=
  ∃ u, Segment b s
    (traceAt b a.state stack a.input a.output q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.QuicEmit.ARM64
