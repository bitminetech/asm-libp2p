import Models.YamuxEmitX86_64Memory
import Requirements.YamuxEmitCalls
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

def target (b : Word) : Job → Word
  | .header .. => yamux_headerBase b
  | .consume .. => chunk_takeBase b

def permissions (r : Rights) : YamuxHeader.X86_64.Permissions :=
  ⟨fun a => r.read a 1,fun a => r.write a 1,fun a => r.execute a 1⟩

def Args (v : Invocation) (s : Cpu) :=
  s.rip = target v.base v.job ∧
  ret s = v.back ∧ s.regs.rsp = v.stack-8 ∧ s.ms = none ∧
  s.regs.rdi = v.first ∧ s.regs.rsi = v.second ∧ s.regs.rdx = v.third ∧
  (∀ r, v.job = .header r → s.regs.rcx = v.buffers.args+24 ∧ s.regs.r8 = v.buffers.args+32)

def Loaded (r : Rights) (v : Invocation) (s : Cpu) : Prop :=
  match v.job with
  | .header _ => YamuxHeader.X86_64.Entry (permissions r) (yamux_headerBase v.base) s
  | .consume _ t => ChunkTake.X86_64.Boundary r (chunk_takeBase v.base) s t

def CallRun (r : Rights) (v : Invocation) (s u : Cpu) : Prop :=
  match v.job with
  | .header _ => YamuxHeader.X86_64.Run (yamux_headerBase v.base) s u
  | .consume _ t => ChunkTake.X86_64.Run r (chunk_takeBase v.base) s u t

def Child (r : Rights) (v : Invocation) (s u : Cpu) :=
  Args v s ∧ Loaded r v s ∧ CallRun r v s u

def Piece (r : Rights) (b stack : Word) (a : Addresses) (q : Request) (e : Edge) (s t : Cpu) :=
  ∃ u, Segment r b s
    (traceAt b a.state stack a.input a.output a.receipt q e) u ∧
    match e.job q with
    | none => u = t
    | some job => Child r ⟨b,resume b e.op,stack,a,q,job⟩ u t

end Libp2p.YamuxEmit.X86_64
