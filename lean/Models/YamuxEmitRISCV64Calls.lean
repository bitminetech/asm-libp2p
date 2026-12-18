import Models.YamuxEmitRISCV64Memory
import Requirements.YamuxEmitCalls
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

def target (b : Word) : Job → Word
  | .header .. => yamux_headerBase b
  | .consume .. => chunk_takeBase b

def headerArgs (v : Invocation) : YamuxHeader.RISCV64.Arguments :=
  let a := v.buffers.args
  ⟨a,a+8,a+16,a+24,a+32⟩

def Args (v : Invocation) (s : Machine) :=
  s.regs.get? .PC = some (target v.base v.job) ∧
  s.regs.get? .x1 = some v.back ∧ s.regs.get? .x2 = some v.stack ∧
  s.regs.get? .x10 = some v.first ∧ s.regs.get? .x11 = some v.second ∧
  s.regs.get? .x12 = some v.third ∧
  (∀ r, v.job = .header r → s.regs.get? .x13 = some (v.buffers.args+24) ∧
    s.regs.get? .x14 = some (v.buffers.args+32))

def chunk_takeCall (v : Invocation) (res : Word) (t : ChunkTake.Request) : ChunkTake.RISCV64.Call :=
  ⟨chunk_takeBase v.base,v.buffers.state,v.buffers.args,v.buffers.body res,v.stack,v.back,t⟩

def Loaded (p : Mapping) (v : Invocation) (s : Machine) : Prop :=
  match v.job with
  | .header _ => YamuxHeader.RISCV64.Entry p s (yamux_headerBase v.base) v.back (headerArgs v)
  | .consume res t => ChunkTake.RISCV64.Boundary (chunk_takeCall v res t) p s

def CallRun (p : Mapping) (v : Invocation) (s u : Machine) : Prop :=
  match v.job with
  | .header _ => YamuxHeader.RISCV64.Run (yamux_headerBase v.base) v.back s u (headerArgs v)
  | .consume res t => ChunkTake.RISCV64.Run (chunk_takeCall v res t) p s u

def Child (p : Mapping) (v : Invocation) (s u : Machine) :=
  Args v s ∧ Loaded p v s ∧ CallRun p v s u

def Piece (p : Mapping) (b stack : Word) (a : Addresses) (q : Request) (stop : Word) (e : Edge) (s t : Machine) :=
  ∃ u, Segment b stop s
    (traceAt b a.state stack a.input a.output a.receipt q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child p ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.YamuxEmit.RISCV64
