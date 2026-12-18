import Models.MplexEmitX86_64Memory
import Requirements.MplexEmitCalls
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] placement

def target (b : Word) : Job → Word
  | .header .. => mplex_headerBase b
  | .consume .. => chunk_takeBase b

def Args (v : Invocation) (s : Cpu) :=
  s.rip = target v.base v.job ∧
  ret s = v.back ∧ s.regs.rsp = v.stack-8 ∧ s.ms = none ∧
  s.regs.rdi = v.first ∧ s.regs.rsi = v.second ∧ (∀ pos t, v.job = .consume pos t → s.regs.rdx = v.third)

def Loaded (r : Rights) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .header _ => MplexHeader.X86_64.Entry (mplex_headerBase v.base) s ∧
    ∀ e ∈ MplexHeader.X86_64.publicTrace (mplex_headerBase v.base) s, permits r e ∧ ∀ j < e.width, r.execute (e.pc+word j) 1
  | .consume _ t => ChunkTake.X86_64.Boundary r (chunk_takeBase v.base) s t

def CallRun (r : Rights) (v : Invocation) (s u : Cpu) : Prop :=
  match v.job with
  | .header _ => MplexHeader.X86_64.Retires (mplex_headerBase v.base) s (MplexHeader.X86_64.publicTrace (mplex_headerBase v.base) s) u
  | .consume _ t => ChunkTake.X86_64.Run r (chunk_takeBase v.base) s u t

def Child (r : Rights) (v : Invocation) (s u : Cpu) :=
  Args v s ∧ packed v (read s.mem) v.buffers.args ∧ Loaded r v s ∧ CallRun r v s u

def Piece (r : Rights) (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (s t : Cpu) :=
  ∃ u, Segment r b s
    (traceAt b a.state stack a.input a.output a.receipt q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child r ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.MplexEmit.X86_64
