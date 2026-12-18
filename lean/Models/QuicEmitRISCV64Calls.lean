import Models.QuicEmitRISCV64Memory
import Requirements.QuicEmitCalls
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

local instance : StreamHandle.RISCV64.Placement := stream_handlePlacement
local instance : QReset.RISCV64.Placement := qresetPlacement

def target (b : Word) : Job → Word
  | .reset .. => qresetBase b
  | .reserve .. => qeventBase b
  | .handle => stream_handleBase b
  | .room .. => qroomBase b
  | .consume .. => chunk_takeBase b

def second (v : Invocation) := v.buffers.args

def third (v : Invocation) := v.third

def Args (v : Invocation) (s : Machine) :=
  s.regs.get? .PC = some (target v.base v.job) ∧
  s.regs.get? .x1 = some v.back ∧ s.regs.get? .x2 = some v.stack ∧
  s.regs.get? .x10 = some v.first ∧ s.regs.get? .x11 = some (second v) ∧
  (∀ a, third v = some a → s.regs.get? .x12 = some a)

def qresetCall (v : Invocation) (t : QReset.Input) : QReset.RISCV64.Call :=
  ⟨qresetBase v.base,v.buffers.events v.q,v.buffers.args,v.stack,v.back,t⟩

def qeventCall (v : Invocation) (t : QEvent.Reservation) : QEvent.RISCV64.Call :=
  ⟨qeventBase v.base,v.buffers.events v.q,v.buffers.args,v.buffers.args+16,v.back,t⟩

def stream_handleCall (v : Invocation)  : StreamHandle.RISCV64.Call :=
  ⟨stream_handleBase v.base,v.buffers.state,v.buffers.args,v.buffers.args+8,v.stack,v.back,v.q.extent,v.q.pick⟩

def chunk_takeCall (v : Invocation) (res : QEvent.Reservation) (t : ChunkTake.Request) : ChunkTake.RISCV64.Call :=
  ⟨chunk_takeBase v.base,v.buffers.state,v.buffers.args,v.buffers.body v.q res,v.stack,v.back,t⟩

def Loaded (p : Mapping) (v : Invocation) (s : Machine) : Prop :=
  match v.job with
  | .reset t => QReset.RISCV64.Entry (qresetCall v t) p s
  | .reserve t => QEvent.RISCV64.Entry (qeventCall v t) p s
  | .handle => StreamHandle.RISCV64.Entry (stream_handleCall v) p s
  | .room head => ShellRoom.RISCV64.Entry p s (qroomBase v.base) (v.buffers.events v.q) v.buffers.args v.back ∧
    ShellRoom.RISCV64.header p s (v.buffers.events v.q) = head
  | .consume res t => ChunkTake.RISCV64.Boundary (chunk_takeCall v res t) p s

def CallRun (p : Mapping) (v : Invocation) (s u : Machine) : Prop :=
  match v.job with
  | .reset t => QReset.RISCV64.Run (qresetCall v t) s u
  | .reserve t => QEvent.RISCV64.Run (qeventCall v t) s u
  | .handle => StreamHandle.RISCV64.Run (stream_handleCall v) s u
  | .room _ => ShellRoom.RISCV64.Run p s u (qroomBase v.base) (v.buffers.events v.q) v.buffers.args v.back
  | .consume res t => ChunkTake.RISCV64.Run (chunk_takeCall v res t) p s u

def Child (p : Mapping) (v : Invocation) (s u : Machine) :=
  Args v s ∧ Loaded p v s ∧ CallRun p v s u

def Piece (p : Mapping) (b stack : Word) (a : Addresses) (q : Request) (stop : Word) (e : Edge) (s t : Machine) :=
  ∃ u, Segment b stop s
    (traceAt b a.state stack a.input a.output q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child p ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.QuicEmit.RISCV64
