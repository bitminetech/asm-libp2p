import Models.QuicEmitX86_64Memory
import Requirements.QuicEmitCalls
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

local instance : StreamHandle.X86_64.Placement := stream_handlePlacement
local instance : QReset.X86_64.Placement := qresetPlacement

def target (b : Word) : Job → Word
  | .reset .. => qresetBase b
  | .reserve .. => qeventBase b
  | .handle => stream_handleBase b
  | .room .. => qroomBase b
  | .consume .. => chunk_takeBase b

def second (v : Invocation) := match v.job with
  | .reset _ => v.stack+8
  | .handle => v.stack+40
  | _ => v.buffers.args

def third (v : Invocation) := match v.job with
  | .handle => some (v.stack+48)
  | _ => v.third

def Args (v : Invocation) (s : Cpu) :=
  s.rip = target v.base v.job ∧
  ret s = v.back ∧ s.regs.rsp = v.stack-8 ∧ s.ms = none ∧
  s.regs.rdi = v.first ∧ s.regs.rsi = second v ∧ (∀ a, third v = some a → s.regs.rdx = a)

def Loaded (r : Rights) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .reset t => QReset.X86_64.Entry (qresetBase v.base) s t
  | .reserve t => QEvent.X86_64.Entry (qeventBase v.base) s t
  | .handle => StreamHandle.X86_64.Entry (stream_handleBase v.base) s v.q.extent v.q.pick
  | .room head => ShellRoom.X86_64.Entry (qroomBase v.base) s ∧ ShellRoom.X86_64.header s = head
  | .consume _ t => ChunkTake.X86_64.Boundary r (chunk_takeBase v.base) s t

def CallRun (r : Rights) (v : Invocation) (s u : Cpu) : Prop :=
  match v.job with
  | .reset t => QReset.X86_64.Run (qresetBase v.base) s t u
  | .reserve t => QEvent.X86_64.Run (qeventBase v.base) s t u
  | .handle => StreamHandle.X86_64.Run (stream_handleBase v.base) s v.q.pick u
  | .room _ => ShellRoom.X86_64.Run (qroomBase v.base) s u
  | .consume _ t => ChunkTake.X86_64.Run r (chunk_takeBase v.base) s u t

def Child (r : Rights) (v : Invocation) (s u : Cpu) :=
  Args v s ∧ Loaded r v s ∧ CallRun r v s u

def Piece (r : Rights) (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (s t : Cpu) :=
  ∃ u, Segment r b s
    (traceAt b a.state stack a.input a.output q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child r ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.QuicEmit.X86_64
