import Models.MplexEmitRISCV64Memory
import Requirements.MplexEmitCalls
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] placement

def target (b : Word) : Job → Word
  | .header .. => mplex_headerBase b
  | .consume .. => chunk_takeBase b

def Args (v : Invocation) (s : Machine) :=
  s.regs.get? .PC = some (target v.base v.job) ∧
  s.regs.get? .x1 = some v.back ∧ s.regs.get? .x2 = some v.stack ∧
  s.regs.get? .x10 = some v.first ∧ s.regs.get? .x11 = some v.second ∧
  (∀ pos t, v.job = .consume pos t → s.regs.get? .x12 = some v.third)

def chunk_takeCall (v : Invocation) (res : Word) (t : ChunkTake.Request) : ChunkTake.RISCV64.Call :=
  ⟨chunk_takeBase v.base,v.buffers.state,v.buffers.args,((v.buffers.output+res) &&& (-8)),v.stack,v.back,t⟩

def Loaded (p : Mapping) (v : Invocation) (s : Machine) : Prop :=
  match v.job with
  | .header _ => MplexHeader.RISCV64.Entry p s (mplex_headerBase v.base) v.first v.second v.stack v.back
  | .consume res t => ChunkTake.RISCV64.Boundary (chunk_takeCall v res t) p s

def CallRun (p : Mapping) (v : Invocation) (s u : Machine) : Prop :=
  match v.job with
  | .header _ => MplexHeader.RISCV64.Invocation p (mplex_headerBase v.base) s (MplexHeader.RISCV64.callTrace p s (mplex_headerBase v.base) v.first) u ∧
    MplexHeader.RISCV64.ClosedInvocation p (mplex_headerBase v.base) v.first v.second v.stack s
      (MplexHeader.RISCV64.callTrace p s (mplex_headerBase v.base) v.first) u
  | .consume res t => ChunkTake.RISCV64.Run (chunk_takeCall v res t) p s u

def Child (p : Mapping) (v : Invocation) (s u : Machine) :=
  Args v s ∧ packed v (fun x => mappedBytes (p.view s) x 8) v.buffers.args ∧ Loaded p v s ∧ CallRun p v s u

def Piece (p : Mapping) (b stack : Word) (a : Addresses) (q : Request) (stop : Word) (e : Edge) (s t : Machine) :=
  ∃ u, Segment b stop s
    (traceAt b a.state stack a.input a.output a.receipt q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child p ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.MplexEmit.RISCV64
